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
use alloc::sync::Arc;

pub struct BusWrapper<B: BusInterface>(pub(crate) Arc<DeviceLock<B>>);

impl<B: BusInterface> Clone for BusWrapper<B> {
    fn clone(&self) -> Self {
        BusWrapper(self.0.clone())
    }
}

pub struct Bus<B: BusInterface> {
    devices: &'static [&'static DeviceData],
    pub intf: BusWrapper<B>,
}

pub trait BusInterface: Sized {}

impl<B: BusInterface> Bus<B> {
    pub fn new(intf: B, devices: &'static [&'static DeviceData]) -> Self {
        Self {
            devices,
            intf: BusWrapper(Arc::new(DeviceLock::new(intf))),
        }
    }

    pub fn probe_driver<
        T: crate::drivers::InitDriver<B>,
        M: crate::drivers::DriverModule<B, Data = T>,
    >(
        &self,
        _module: &M,
    ) -> crate::drivers::Result<T> {
        // Registration used to prepend each device. Keep last-listed-first probing.
        for device in self.devices.iter().rev() {
            if let Ok(driver) = M::probe(device) {
                return Ok(driver);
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

        let bus = Bus::new(Controller(0), &[]);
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
}
