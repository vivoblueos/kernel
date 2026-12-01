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

//! Exclusive spin locks for short, non-sleeping kernel critical sections.
//!
//! On SMP, a spin mutex excludes other CPUs. On UP, the kernel interrupt
//! mask serializes a per-lock flag, including attempts from IRQ handlers.
//! The flag remains necessary for exclusive access even on a single CPU.
//!
//! Locks are non-recursive. Taking a held lock again on the same CPU
//! deadlocks on SMP and aborts on UP. Use `try_lock` to return immediately
//! when the lock is busy.

#[cfg(not(smp))]
mod up;

#[cfg(smp)]
use super::local_context::PreemptDisabled;
use crate::support::DisableInterruptGuard;
use core::ops::{Deref, DerefMut};
#[cfg(smp)]
use spin::{Mutex, MutexGuard};
#[cfg(not(smp))]
use up::{Mutex, MutexGuard};

/// Disables preemption while waiting for or holding the lock. Local kernel IRQs
/// may still run. Use [`SpinLockIrq`] if an IRQ handler also takes the lock.
pub struct SpinLock<T: ?Sized>(Mutex<T>);

/// Masks local kernel IRQs before taking the lock and keeps them masked until
/// the guard is released.
pub struct SpinLockIrq<T: ?Sized>(Mutex<T>);

/// Holds the lock and the CPU-local state established before acquisition.
#[must_use = "dropping the guard releases the spin lock"]
pub struct Guard<'a, T: ?Sized, C> {
    // Fields drop in declaration order: unlock before restoring IRQs or
    // allowing a pending context switch.
    inner: MutexGuard<'a, T>,
    context: C,
}

#[cfg(not(smp))]
pub type SpinLockGuard<'a, T> = up::MutexGuard<'a, T, true>;
#[cfg(smp)]
pub type SpinLockGuard<'a, T> = Guard<'a, T, PreemptDisabled>;
pub type SpinLockIrqGuard<'a, T, C = DisableInterruptGuard> = Guard<'a, T, C>;

#[cfg(smp)]
impl<'a, T: ?Sized, C> Guard<'a, T, C> {
    fn lock(lock: &'a Mutex<T>, context: C) -> Self {
        Self {
            inner: lock.lock(),
            context,
        }
    }

    fn try_lock(lock: &'a Mutex<T>, context: C) -> Option<Self> {
        Some(Self {
            inner: lock.try_lock()?,
            context,
        })
    }
}

impl<T: ?Sized, C> Deref for Guard<'_, T, C> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.inner
    }
}

impl<T: ?Sized, C> DerefMut for Guard<'_, T, C> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.inner
    }
}

impl<T> SpinLock<T> {
    pub const fn new(value: T) -> Self {
        Self(Mutex::new(value))
    }
}

#[cfg(smp)]
impl<T: ?Sized> SpinLock<T> {
    pub fn lock(&self) -> SpinLockGuard<'_, T> {
        let preempt = PreemptDisabled::new();
        Guard::lock(&self.0, preempt)
    }

    #[must_use]
    pub fn try_lock(&self) -> Option<SpinLockGuard<'_, T>> {
        let preempt = PreemptDisabled::new();
        Guard::try_lock(&self.0, preempt)
    }
}

impl<T> SpinLockIrq<T> {
    pub const fn new(value: T) -> Self {
        Self(Mutex::new(value))
    }
}

impl<T: ?Sized> SpinLockIrq<T> {
    /// Run a short operation without creating an owned IRQ guard.
    ///
    /// # Safety
    /// The operation must satisfy the constraints of `with_saved_irq_flags`.
    #[inline]
    pub(super) unsafe fn with_irqsave<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        // SAFETY: the caller supplies the bounded operation. The mutex guard
        // drops before the enclosing scope restores the original IRQ flags.
        // On UP the same mask protects the flag from acquisition through drop.
        unsafe { super::local_context::with_saved_irq_flags(|_| f(&mut *self.0.lock())) }
    }

    #[cfg(smp)]
    pub fn lock(&self) -> SpinLockIrqGuard<'_, T> {
        Guard::lock(&self.0, DisableInterruptGuard::new())
    }

    #[cfg(smp)]
    #[must_use]
    pub fn try_lock(&self) -> Option<SpinLockIrqGuard<'_, T>> {
        Guard::try_lock(&self.0, DisableInterruptGuard::new())
    }

    /// Reuses the caller's IRQ mask for the lifetime of the returned guard.
    pub fn lock_with<'a>(
        &'a self,
        irq: &'a DisableInterruptGuard,
    ) -> SpinLockIrqGuard<'a, T, &'a DisableInterruptGuard> {
        Guard::lock(&self.0, irq)
    }

    #[must_use]
    pub fn try_lock_with<'a>(
        &'a self,
        irq: &'a DisableInterruptGuard,
    ) -> Option<SpinLockIrqGuard<'a, T, &'a DisableInterruptGuard>> {
        Guard::try_lock(&self.0, irq)
    }
}

impl<T: ?Sized> SpinLockIrqGuard<'_, T> {
    /// Borrows the IRQ mask owned by this guard.
    pub fn irq_guard(&self) -> &DisableInterruptGuard {
        &self.context
    }
}

impl<T: ?Sized> core::fmt::Debug for SpinLock<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SpinLock").finish_non_exhaustive()
    }
}

impl<T: ?Sized> core::fmt::Debug for SpinLockIrq<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SpinLockIrq").finish_non_exhaustive()
    }
}
