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

use super::DeviceData;
use crate::sync::RwSpinLock;
use crate::sync::SpinLockIrq;
use alloc::vec::Vec;
use blueos_infra::tinyarc::TinyArc;

pub struct BusWrapper<B: BusInterface>(pub(crate) TinyArc<RwSpinLock<B>>);

impl<B: BusInterface> Clone for BusWrapper<B> {
    fn clone(&self) -> Self {
        BusWrapper(self.0.clone())
    }
}

pub struct Bus<B: BusInterface> {
    devices: SpinLockIrq<Vec<&'static DeviceData>>,
    pub intf: BusWrapper<B>,
}

unsafe impl<B: BusInterface> Send for Bus<B> {}
unsafe impl<B: BusInterface> Sync for Bus<B> {}

pub trait BusInterface: Sized {}

impl<B: BusInterface> Bus<B> {
    pub fn new(intf: B) -> Self {
        Self {
            devices: SpinLockIrq::new(Vec::new()),
            intf: BusWrapper(TinyArc::new(RwSpinLock::new(intf))),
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
