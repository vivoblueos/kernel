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

use super::{io_lock::DeviceLock, DeviceData};
use crate::sync::SpinLockIrq;
use alloc::{sync::Arc, vec::Vec};

pub struct BusWrapper<B: BusInterface>(pub(crate) Arc<DeviceLock<B>>);

impl<B: BusInterface> Clone for BusWrapper<B> {
    fn clone(&self) -> Self {
        BusWrapper(self.0.clone())
    }
}

pub struct Bus<B: BusInterface> {
    devices: SpinLockIrq<Vec<&'static DeviceData>>,
    pub intf: BusWrapper<B>,
}

pub trait BusInterface: Sized {}

impl<B: BusInterface> Bus<B> {
    pub fn new(intf: B) -> Self {
        Self {
            devices: SpinLockIrq::new(Vec::new()),
            intf: BusWrapper(Arc::new(DeviceLock::new(intf))),
        }
    }

    /// Append a permanent descriptor in thread or boot context. A probe
    /// already in progress keeps its original list and registration order.
    pub fn register_device(&self, dev: &'static DeviceData) -> crate::drivers::Result<()> {
        let mut list = self.devices.lock();
        list.try_reserve(1)
            .map_err(|_| crate::error::code::ENOMEM)?;
        list.push(dev);
        Ok(())
    }

    pub fn probe_driver<
        T: crate::drivers::InitDriver<B>,
        M: crate::drivers::DriverModule<B, Data = T>,
    >(
        &self,
        _module: &M,
    ) -> crate::drivers::Result<T> {
        // Registration only appends permanent descriptors. Fix the upper
        // bound on the first pass and copy a bounded batch of references
        // per lock acquisition. Driver callbacks run without the lock.
        const BATCH: usize = 8;
        let mut end = usize::MAX;
        while end != 0 {
            let devices = self.devices.lock();
            let prefix = &devices[..end.min(devices.len())];
            end = prefix.len().saturating_sub(BATCH);
            let mut newest = prefix[end..].iter().rev().copied();
            let batch: [_; BATCH] = core::array::from_fn(|_| newest.next());
            drop(devices);
            for device in batch.into_iter().flatten() {
                if let Ok(driver) = M::probe(device) {
                    return Ok(driver);
                }
            }
        }

        Err(crate::error::code::ENODEV)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{scheduler, sync, thread, time::Tick};
    use core::sync::atomic::{AtomicUsize, Ordering};

    #[blueos_test_macro::test]
    fn shared_bus_transaction_allows_sleep_and_serializes_waiters() {
        struct Controller(u32);
        impl BusInterface for Controller {}

        let bus = Bus::new(Controller(0));
        let done = alloc::sync::Arc::new(AtomicUsize::new(0));
        let mut first = bus.intf.0.lock();
        first.0 = 1;
        let peer = bus.intf.clone();
        let worker_done = done.clone();
        let worker = thread::spawn(move || {
            let mut second = peer.0.lock();
            assert_eq!(second.0, 2);
            second.0 = 3;
            drop(second);
            worker_done.store(1, Ordering::Release);
            sync::wake(&worker_done);
        })
        .unwrap();

        let deadline = Tick::after(Tick(100));
        scheduler::suspend_me_for::<()>(Tick(1), None);
        while worker.state() != thread::SUSPENDED {
            assert!(!deadline.is_elapsed(), "device waiter did not block");
            scheduler::suspend_me_for::<()>(Tick(1), None);
        }
        assert!(!sync::execution_guard_held());
        assert_eq!(first.0, 1);
        first.0 = 2;
        drop(first);
        sync::wait_until(1, &done);
        assert_eq!(bus.intf.0.lock().0, 3);
    }

    #[blueos_test_macro::test]
    fn contended_handoff_reaches_all_waiters() {
        // Cell is Send but not Sync. The bus must serialize every access.
        struct Controller(core::cell::Cell<usize>);
        impl BusInterface for Controller {}
        let bus = Bus::new(Controller(core::cell::Cell::new(0)));
        let first = bus.intf.0.lock();
        let done = Arc::new(AtomicUsize::new(0));
        let mut workers = Vec::new();
        for _ in 0..3 {
            let peer = bus.intf.clone();
            let done = done.clone();
            workers.push(
                thread::spawn(move || {
                    for _ in 0..32 {
                        let guard = peer.0.lock();
                        let previous = guard.0.get();
                        scheduler::yield_me();
                        guard.0.set(previous + 1);
                    }
                    done.fetch_add(1, Ordering::Release);
                })
                .unwrap(),
            );
        }
        let deadline = Tick::after(Tick(500));
        while workers
            .iter()
            .any(|worker| worker.state() != thread::SUSPENDED)
        {
            assert!(!deadline.is_elapsed(), "waiters did not park");
            scheduler::suspend_me_for::<()>(Tick(1), None);
        }
        drop(first);
        while done.load(Ordering::Acquire) != workers.len() {
            assert!(!deadline.is_elapsed(), "lost device wakeup");
            scheduler::suspend_me_for::<()>(Tick(1), None);
        }
        assert_eq!(bus.intf.0.lock().0.get(), 3 * 32);
    }
}
