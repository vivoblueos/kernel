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
use blueos_infra::tinyarc::TinyArc;

pub struct BusWrapper<B: BusInterface>(pub(crate) TinyArc<RwSpinLock<B>>);

impl<B: BusInterface> Clone for BusWrapper<B> {
    fn clone(&self) -> Self {
        BusWrapper(self.0.clone())
    }
}

pub struct Bus<B: BusInterface> {
    devices: &'static [&'static DeviceData],
    pub intf: BusWrapper<B>,
}

unsafe impl<B: BusInterface> Send for Bus<B> {}
unsafe impl<B: BusInterface> Sync for Bus<B> {}

pub trait BusInterface: Sized {}

impl<B: BusInterface> Bus<B> {
    pub fn new(intf: B, devices: &'static [&'static DeviceData]) -> Self {
        Self {
            devices,
            intf: BusWrapper(TinyArc::new(RwSpinLock::new(intf))),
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
