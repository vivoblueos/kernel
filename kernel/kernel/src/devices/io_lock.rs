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

use crate::{sync::semaphore::WaitChannel, types::NotThreadSafe};
use core::{
    cell::UnsafeCell,
    ops::{Deref, DerefMut},
};

#[cfg(all(not(smp), target_arch = "riscv32", not(target_feature = "a")))]
type State = core::cell::Cell<usize>;
#[cfg(not(all(not(smp), target_arch = "riscv32", not(target_feature = "a"))))]
use core::sync::atomic::{AtomicUsize as State, Ordering};

const FREE: usize = 0;
const HELD: usize = 1;
const CONTENDED: usize = 2;

/// Serializes a device operation which may yield or sleep. At boot an
/// uncontended acquisition needs no running thread. Only thread context may wait.
pub(crate) struct DeviceLock<T: ?Sized> {
    state: State,
    waiters: WaitChannel,
    data: UnsafeCell<T>,
}

// SAFETY: only a transition out of FREE grants a guard. All state access
// is serialized by the local IRQ mask on single-core RV32 without the
// A extension, and by acquire/release atomics everywhere else.
// The guard is local to its thread and T can move between owners.
unsafe impl<T: ?Sized + Send> Sync for DeviceLock<T> {}

impl<T> DeviceLock<T> {
    pub(crate) fn new(data: T) -> Self {
        Self {
            state: State::new(FREE),
            waiters: WaitChannel::new(),
            data: UnsafeCell::new(data),
        }
    }
}

impl<T: ?Sized> DeviceLock<T> {
    // A fast acquisition must never clear another thread's CONTENDED
    // marker. A slow acquisition sets the marker even if the lock was free.
    #[cfg(all(not(smp), target_arch = "riscv32", not(target_feature = "a")))]
    #[inline]
    fn transition(&self, next: usize) -> usize {
        // Avoid out-of-line libatomic calls on RV32IMC.
        // SAFETY: this bounded operation only accesses the state cell.
        // It cannot schedule, re-enable IRQs or return a guard.
        unsafe {
            crate::sync::local_context::with_saved_irq_flags(|_| {
                let old = self.state.get();
                if old == FREE || next != HELD {
                    self.state.set(next);
                }
                old
            })
        }
    }

    #[cfg(not(all(not(smp), target_arch = "riscv32", not(target_feature = "a"))))]
    #[inline]
    fn transition(&self, next: usize) -> usize {
        match next {
            HELD => self
                .state
                .compare_exchange(FREE, HELD, Ordering::Acquire, Ordering::Relaxed)
                .unwrap_or_else(|old| old),
            CONTENDED => self.state.swap(CONTENDED, Ordering::Acquire),
            FREE => self.state.swap(FREE, Ordering::Release),
            _ => unreachable!(),
        }
    }

    #[inline]
    pub(crate) fn lock(&self) -> DeviceGuard<'_, T> {
        debug_assert!(!crate::irq::is_in_irq());
        if self.transition(HELD) != FREE {
            // Recheck under the queue lock. If unlock won the race we
            // acquire here. Otherwise unlock observes CONTENDED and must
            // take that same queue lock before waking a waiter. Carry the
            // marker through handoff for any sleepers still in the queue.
            self.waiters
                .wait_until(|| self.transition(CONTENDED) == FREE);
        }
        DeviceGuard {
            lock: self,
            _local: NotThreadSafe,
        }
    }
}

#[must_use]
pub(crate) struct DeviceGuard<'a, T: ?Sized> {
    lock: &'a DeviceLock<T>,
    _local: NotThreadSafe,
}

impl<T: ?Sized> Deref for DeviceGuard<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        // SAFETY: this guard owns the lock.
        unsafe { &*self.lock.data.get() }
    }
}

impl<T: ?Sized> DerefMut for DeviceGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: this guard owns the lock and is borrowed exclusively.
        unsafe { &mut *self.lock.data.get() }
    }
}

impl<T: ?Sized> Drop for DeviceGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        if self.lock.transition(FREE) == CONTENDED {
            self.lock.waiters.notify_one();
        }
    }
}
