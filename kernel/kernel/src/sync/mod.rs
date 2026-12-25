// Copyright (c) 2025 vivo Mobile Communication Co., Ltd.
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

pub mod atomic_wait;
pub use atomic_wait::{atomic_wait, atomic_wake};
pub mod delay;
pub use delay::KernelDelay;
pub(crate) mod local_context;
pub use local_context::execution_guard_held;
pub mod mqueue;
pub mod mutex;
pub mod posix_mqueue;
#[cfg(kernel_async)]
pub mod rcu;
pub mod rwspinlock;
pub mod semaphore;
pub mod spinlock;
pub use mqueue::MessageQueue;
pub use mutex::{Mutex, MutexGuard};
pub use rwspinlock::{RwSpinLock, RwSpinLockGuard, RwSpinLockReadGuard, RwSpinLockWriteGuard};
pub use semaphore::Semaphore;
pub use spinlock::{SpinLock, SpinLockGuard, SpinLockIrq, SpinLockIrqGuard};
pub mod barrier;
pub use barrier::ConstBarrier;
#[cfg(event_flags)]
pub mod event_flags;

use crate::time::Tick;
use core::sync::atomic::{AtomicUsize, Ordering};

pub fn wait_until(expected: usize, signal: &AtomicUsize) {
    loop {
        let current = signal.load(Ordering::Acquire);
        if current == expected {
            break;
        }
        atomic_wait(signal, current, Tick::MAX);
    }
}

pub fn wake(signal: &AtomicUsize) {
    atomic_wake(signal, usize::MAX);
}

// This routine might be used when round robin is enabled.
pub fn spin_until(expected: usize, signal: &AtomicUsize) {
    loop {
        let current = signal.load(Ordering::Acquire);
        if current == expected {
            break;
        }
        core::hint::spin_loop();
    }
}
