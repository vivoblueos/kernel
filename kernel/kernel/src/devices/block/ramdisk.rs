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

//! A volatile block device backed directly by the bootloader's raw initrd.
use super::{Block, BlockDriverOps, DeviceId, DeviceManager, ErrorType, RwSpinLock};
use alloc::sync::Arc;
use embedded_io::ErrorKind;

pub(crate) const NAME: &str = "ram0";
const SECTOR_SIZE: usize = 512;

struct RamDisk<'a>(&'a mut [u8]);

impl<'a> RamDisk<'a> {
    fn new(bytes: &'a mut [u8]) -> Result<Self, ErrorKind> {
        if bytes.is_empty() || !bytes.len().is_multiple_of(SECTOR_SIZE) {
            return Err(ErrorKind::InvalidInput);
        }
        Ok(Self(bytes))
    }

    fn blocks(&mut self, sector: usize, len: usize) -> Result<&mut [u8], ErrorKind> {
        if !len.is_multiple_of(SECTOR_SIZE) {
            return Err(ErrorKind::InvalidInput);
        }
        let offset = sector
            .checked_mul(SECTOR_SIZE)
            .ok_or(ErrorKind::InvalidInput)?;
        self.0
            .get_mut(offset..)
            .and_then(|tail| tail.get_mut(..len))
            .ok_or(ErrorKind::InvalidInput)
    }
}

impl ErrorType for RamDisk<'_> {
    type Error = ErrorKind;
}

impl BlockDriverOps for RamDisk<'_> {
    fn id(&self) -> DeviceId {
        DeviceId::new(1, 0)
    }

    fn capacity(&self) -> u64 {
        (self.0.len() / SECTOR_SIZE) as u64
    }

    fn sector_size(&self) -> u16 {
        SECTOR_SIZE as u16
    }

    fn read_blocks(&mut self, sector: usize, buf: &mut [u8]) -> Result<(), ErrorKind> {
        buf.copy_from_slice(self.blocks(sector, buf.len())?);
        Ok(())
    }

    fn write_blocks(&mut self, sector: usize, buf: &[u8]) -> Result<(), ErrorKind> {
        self.blocks(sector, buf.len())?.copy_from_slice(buf);
        Ok(())
    }

    fn flush(&mut self) -> Result<(), ErrorKind> {
        Ok(())
    }
}

pub(crate) fn register(bytes: &'static mut [u8]) -> Result<(), ErrorKind> {
    let driver = Arc::new(RwSpinLock::new(RamDisk::new(bytes)?));
    let block = Block::<ErrorKind, SECTOR_SIZE>::new(NAME, driver)?;
    DeviceManager::get().register_device(NAME.into(), Arc::new(block))
}

#[cfg(test)]
mod tests {
    use super::*;
    use blueos_test_macro::test;

    #[test]
    fn ramdisk_bounds_and_sector_io() {
        let mut data = [0u8; 3 * SECTOR_SIZE];
        assert!(RamDisk::new(&mut []).is_err());
        assert!(RamDisk::new(&mut data[1..]).is_err());
        let mut disk = RamDisk::new(&mut data).unwrap();
        assert_eq!(disk.id(), DeviceId::new(1, 0));
        assert_eq!(disk.capacity(), 3);
        let mut buf = [0x55; 2 * SECTOR_SIZE];
        disk.write_blocks(1, &buf).unwrap();
        disk.flush().unwrap();
        buf.fill(0);
        disk.read_blocks(1, &mut buf).unwrap();
        assert!(buf.iter().all(|&b| b == 0x55));
        assert!(disk.read_blocks(2, &mut buf).is_err());
        assert!(disk.write_blocks(usize::MAX, &buf).is_err());
        assert!(disk.write_blocks(0, &buf[1..]).is_err());
        assert!(data[..SECTOR_SIZE].iter().all(|&b| b == 0));
    }
}
