// Copyright (c) 2026 vivo Mobile Communication Co., Ltd.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//       http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! The kernel IRQ mask serializes the flag on the only CPU. The flag is
//! needed even on UP, since safe code can re-enter or forget a guard.
//! IRQ save/restore provides compiler barriers. Plain locks restore the
//! original mask after claiming the flag and mask again before releasing
//! it. IRQ locks keep the mask across the entire borrow.

use super::{Guard, SpinLock, SpinLockGuard, SpinLockIrq, SpinLockIrqGuard};
use crate::{support::DisableInterruptGuard, sync::local_context, types::NotSend};
use core::{
    cell::{Cell, UnsafeCell},
    ops::{Deref, DerefMut},
};

pub(super) struct Mutex<T: ?Sized> {
    held: Cell<bool>,
    data: UnsafeCell<T>,
}

// SAFETY: local_context enforces a single CPU and excludes IRQs above the
// kernel mask. All accesses to held are masked, and only one live guard can
// access data. The payload may pass between threads, so it must be Send.
unsafe impl<T: ?Sized + Send> Sync for Mutex<T> {}

impl<T> Mutex<T> {
    pub(super) const fn new(value: T) -> Self {
        Self {
            held: Cell::new(false),
            data: UnsafeCell::new(value),
        }
    }
}

#[cold]
fn busy() -> ! {
    // A recursive lock may be the allocator or the logger itself.
    core::intrinsics::abort()
}

impl<T: ?Sized> Mutex<T> {
    /// # Safety
    /// Mask kernel IRQs for acquisition and every use or drop of the guard.
    unsafe fn try_lock(&self) -> Option<MutexGuard<'_, T>> {
        if self.held.get() {
            return None;
        }
        self.held.set(true);
        // SAFETY: we just claimed this flag under the caller's IRQ mask.
        Some(unsafe { MutexGuard::new(self) })
    }

    /// # Safety
    /// Same as `try_lock`.
    pub(super) unsafe fn lock(&self) -> MutexGuard<'_, T> {
        // SAFETY: the caller supplies the IRQ mask.
        unsafe { self.try_lock() }.unwrap_or_else(|| busy())
    }
}

impl<'a, T: ?Sized> Guard<'a, T, &'a DisableInterruptGuard> {
    pub(super) fn lock(lock: &'a Mutex<T>, context: &'a DisableInterruptGuard) -> Self {
        Self::try_lock(lock, context).unwrap_or_else(|| busy())
    }

    pub(super) fn try_lock(lock: &'a Mutex<T>, context: &'a DisableInterruptGuard) -> Option<Self> {
        Some(Self {
            // SAFETY: the borrowed IRQ mask outlives inner.
            inner: unsafe { lock.try_lock()? },
            context,
        })
    }
}

impl<T: ?Sized> SpinLockIrq<T> {
    #[inline]
    pub fn lock(&self) -> SpinLockIrqGuard<'_, T> {
        self.try_lock().unwrap_or_else(|| busy())
    }

    #[inline]
    #[must_use]
    pub fn try_lock(&self) -> Option<SpinLockIrqGuard<'_, T>> {
        let context = DisableInterruptGuard::try_lock_local(&self.0.held)?;
        Some(Guard {
            // SAFETY: context owns the mask and we claimed this flag.
            inner: unsafe { MutexGuard::new(&self.0) },
            context,
        })
    }
}

impl<T: ?Sized> SpinLock<T> {
    #[inline(always)]
    pub fn lock(&self) -> SpinLockGuard<'_, T> {
        self.try_lock().unwrap_or_else(|| busy())
    }

    #[inline(always)]
    #[must_use]
    pub fn try_lock(&self) -> Option<SpinLockGuard<'_, T>> {
        local_context::try_lock_preempt(&self.0.held).then(|| {
            // SAFETY: we claimed this flag and disabled preemption together.
            unsafe { MutexGuard::new(&self.0) }
        })
    }
}

/// With `PREEMPT`, release the flag and the preemption lease together.
/// IRQ locks release the flag under the enclosing mask.
#[must_use = "dropping the guard releases the spin lock"]
pub struct MutexGuard<'a, T: ?Sized, const PREEMPT: bool = false> {
    lock: &'a Mutex<T>,
    _not_send: NotSend,
}

// SAFETY: a shared guard only exposes &T. Only the owning CPU can drop
// the guard or access the flag, even when T is Sync but not Send.
unsafe impl<T: ?Sized + Sync, const P: bool> Sync for MutexGuard<'_, T, P> {}

impl<'a, T: ?Sized, const P: bool> MutexGuard<'a, T, P> {
    /// # Safety
    /// The caller uniquely owns the flag and its corresponding execution
    /// context: a preemption lease for P, otherwise a live IRQ mask.
    unsafe fn new(lock: &'a Mutex<T>) -> Self {
        Self {
            lock,
            _not_send: NotSend,
        }
    }
}

impl<T: ?Sized, const P: bool> Deref for MutexGuard<'_, T, P> {
    type Target = T;

    fn deref(&self) -> &T {
        // SAFETY: the flag stays set for this borrow. Sharing requires T: Sync.
        unsafe { &*self.lock.data.get() }
    }
}

impl<T: ?Sized, const P: bool> DerefMut for MutexGuard<'_, T, P> {
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: only this guard can access data and it is uniquely borrowed.
        unsafe { &mut *self.lock.data.get() }
    }
}

impl<T: ?Sized, const P: bool> Drop for MutexGuard<'_, T, P> {
    #[inline(always)]
    fn drop(&mut self) {
        if P {
            // SAFETY: only a successful plain lock creates this non-Send guard.
            unsafe { local_context::unlock_preempt(&self.lock.held) }
        } else {
            // The enclosing IRQ guard or scoped IRQ mask is still live.
            self.lock.held.set(false);
        }
    }
}
