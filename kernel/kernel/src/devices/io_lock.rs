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

use crate::{
    scheduler::InsertByPrio,
    sync::Semaphore,
    types::{Arc, NotThreadSafe},
};
use core::{
    cell::UnsafeCell,
    ops::{Deref, DerefMut},
};

/// Serializes a device operation which may yield or sleep. At boot an
/// uncontended acquisition needs no running thread. Only thread context may wait.
pub(crate) struct DeviceLock<T: ?Sized> {
    permit: Arc<Semaphore>,
    data: UnsafeCell<T>,
}

// SAFETY: the private semaphore starts with one permit. Only the guard
// exposes the payload, and its destructor returns exactly that permit.
unsafe impl<T: ?Sized + Send> Sync for DeviceLock<T> {}

impl<T> DeviceLock<T> {
    pub(crate) fn new(data: T) -> Self {
        Self {
            permit: Semaphore::create(),
            data: UnsafeCell::new(data),
        }
    }
}

impl<T: ?Sized> DeviceLock<T> {
    pub(crate) fn lock(&self) -> DeviceGuard<'_, T> {
        assert!(self.permit.acquire_notimeout::<InsertByPrio>());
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
        // SAFETY: this guard owns the only permit.
        unsafe { &*self.lock.data.get() }
    }
}

impl<T: ?Sized> DerefMut for DeviceGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: this guard owns the only permit and is borrowed exclusively.
        unsafe { &mut *self.lock.data.get() }
    }
}

impl<T: ?Sized> Drop for DeviceGuard<'_, T> {
    fn drop(&mut self) {
        self.lock.permit.release();
    }
}
