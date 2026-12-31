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

use crate::devices::{io_lock::DeviceLock, Device, DeviceClass, DeviceId, DeviceManager};
use alloc::{boxed::Box, string::String, sync::Arc, vec};
use core::cmp::min;
use embedded_io::{Error as IOError, ErrorKind};

#[cfg(enable_block)]
use crate::drivers::flash::spi_flash::FlashBlockError;
#[cfg(enable_block)]
use crate::drivers::flash::spi_flash_cmd::FlashError;

#[cfg(virtio)]
use crate::devices::virtio::VirtioHal;
#[cfg(virtio)]
use virtio_drivers::{
    device::blk::{VirtIOBlk, SECTOR_SIZE},
    transport::SomeTransport,
    Hal,
};

#[cfg(virtio)]
pub const VIRTUAL_STORAGE_NAME: &str = "virt-storage";

#[derive(Debug, Clone, Eq, PartialEq, thiserror::Error)]
pub enum BlockError<T> {
    #[error("Error from the driver: {0}")]
    Driver(#[from] T),
}

#[cfg(virtio)]
impl embedded_io::Error for BlockError<virtio_drivers::Error> {
    fn kind(&self) -> ErrorKind {
        match self {
            BlockError::Driver(error) => match error {
                virtio_drivers::Error::QueueFull => ErrorKind::Other,
                virtio_drivers::Error::NotReady => ErrorKind::Other,
                virtio_drivers::Error::WrongToken => ErrorKind::InvalidData,
                virtio_drivers::Error::AlreadyUsed => ErrorKind::Other,
                virtio_drivers::Error::InvalidParam => ErrorKind::InvalidInput,
                virtio_drivers::Error::DmaError => ErrorKind::OutOfMemory,
                virtio_drivers::Error::IoError => ErrorKind::Other,
                virtio_drivers::Error::Unsupported => ErrorKind::Unsupported,
                virtio_drivers::Error::ConfigSpaceTooSmall => ErrorKind::InvalidInput,
                virtio_drivers::Error::ConfigSpaceMissing => ErrorKind::InvalidInput,
                virtio_drivers::Error::SocketDeviceError(_socket_error) => ErrorKind::Other,
            },
        }
    }
}

#[cfg(enable_block)]
impl embedded_io::Error for BlockError<FlashBlockError> {
    fn kind(&self) -> ErrorKind {
        match self {
            BlockError::Driver(error) => match error {
                FlashBlockError::Flash(flash_err) => match flash_err {
                    FlashError::Spi(_) => ErrorKind::Other,
                    FlashError::NotReady => ErrorKind::Other,
                    FlashError::JedecMismatch { .. } => ErrorKind::NotFound,
                    FlashError::WriteEnableFailed => ErrorKind::Other,
                    FlashError::Timeout => ErrorKind::TimedOut,
                    FlashError::AddrOverflow { .. } => ErrorKind::InvalidInput,
                    FlashError::InvalidParam(_) => ErrorKind::InvalidInput,
                },
            },
        }
    }
}

pub trait ErrorType {
    type Error: embedded_io::Error;
}

/// The driver is owned by a DeviceLock. It moves between lock holders
/// but is never shared directly.
pub trait BlockDriverOps: Send + ErrorType {
    /// Gets the capacity of the block device, in 512 byte ([`SECTOR_SIZE`]) sectors.
    fn capacity(&self) -> u64;
    /// Get the sector size in bytes.
    fn sector_size(&self) -> u16;
    /// Reads one or more blocks into the given buffer.
    fn read_blocks(&mut self, block_id: usize, buf: &mut [u8]) -> Result<(), Self::Error>;
    /// Writes the contents of the given buffer to a block or blocks.
    fn write_blocks(&mut self, block_id: usize, buf: &[u8]) -> Result<(), Self::Error>;
    /// Requests the device to flush any pending writes to storage.
    fn flush(&mut self) -> Result<(), Self::Error>;
}

#[cfg(virtio)]
impl<H: Hal> ErrorType for VirtIOBlk<H, SomeTransport<'static>> {
    type Error = BlockError<virtio_drivers::Error>; // : io::Error
}

#[cfg(virtio)]
impl<H: Hal> BlockDriverOps for VirtIOBlk<H, SomeTransport<'static>> {
    fn capacity(&self) -> u64 {
        self.capacity()
    }

    fn read_blocks(&mut self, block_id: usize, buf: &mut [u8]) -> Result<(), Self::Error> {
        match self.read_blocks(block_id, buf) {
            Ok(_) => Ok(()),
            Err(error) => Err(BlockError::Driver(error)),
        }
    }

    fn write_blocks(&mut self, block_id: usize, buf: &[u8]) -> Result<(), Self::Error> {
        match self.write_blocks(block_id, buf) {
            Ok(_) => Ok(()),
            Err(error) => Err(BlockError::Driver(error)),
        }
    }

    fn flush(&mut self) -> Result<(), Self::Error> {
        match self.flush() {
            Ok(_) => Ok(()),
            Err(error) => Err(BlockError::Driver(error)),
        }
    }

    fn sector_size(&self) -> u16 {
        SECTOR_SIZE.try_into().unwrap()
    }
}

#[cfg(virtio)]
pub fn init_virtio_block(
    driver: VirtIOBlk<VirtioHal, SomeTransport<'static>>,
) -> Result<(), ErrorKind> {
    let block =
        Block::<BlockError<virtio_drivers::Error>, SECTOR_SIZE>::new(VIRTUAL_STORAGE_NAME, driver)?;
    DeviceManager::get().register_device(String::from(VIRTUAL_STORAGE_NAME), Arc::new(block))
}

pub struct Block<E: embedded_io::Error, const SECTOR_SIZE: usize> {
    driver: Box<DeviceLock<dyn BlockDriverOps<Error = E>>>,
    name: String,
    total_size: u64, // in bytes
}

impl<E: embedded_io::Error, const SECTOR_SIZE: usize> Block<E, SECTOR_SIZE> {
    pub fn new(
        name: &str,
        driver: impl BlockDriverOps<Error = E> + 'static,
    ) -> Result<Self, ErrorKind> {
        let total_size = driver
            .capacity()
            .checked_mul(SECTOR_SIZE as u64)
            .ok_or(ErrorKind::InvalidInput)?;
        Ok(Block {
            driver: Box::new(DeviceLock::new(driver)),
            name: String::from(name),
            total_size,
        })
    }
}

impl<E: embedded_io::Error, const SECTOR_SIZE: usize> Device for Block<E, SECTOR_SIZE> {
    fn name(&self) -> String {
        self.name.clone()
    }

    fn class(&self) -> DeviceClass {
        DeviceClass::Block
    }

    fn id(&self) -> DeviceId {
        todo!()
    }

    fn read(&self, pos: u64, buf: &mut [u8], _is_nonblocking: bool) -> Result<usize, ErrorKind> {
        // TODO: handle nonblocking read
        let max_read = min(buf.len() as u64, self.total_size.saturating_sub(pos)) as usize;
        if max_read == 0 {
            return Ok(0);
        }
        // Calculate starting sector and offset
        let start_sector = (pos / SECTOR_SIZE as u64) as usize;
        let sector_offset = (pos % SECTOR_SIZE as u64) as usize;
        let sectors_coverred = (sector_offset + max_read).div_ceil(SECTOR_SIZE);
        let mut sector_buf = vec![0u8; sectors_coverred * SECTOR_SIZE];
        self.driver
            .lock()
            .read_blocks(start_sector, &mut sector_buf)
            .map_err(|e| IOError::kind(&e))?;
        // Copy to output buffer
        buf[..max_read].copy_from_slice(&sector_buf[sector_offset..sector_offset + max_read]);
        Ok(max_read)
    }

    fn write(&self, pos: u64, buf: &[u8], _is_nonblocking: bool) -> Result<usize, ErrorKind> {
        // TODO: handle nonblocking write
        let total_write_size = min(buf.len() as u64, self.total_size.saturating_sub(pos)) as usize;
        if total_write_size == 0 {
            return Ok(0);
        }
        let mut data = &buf[..total_write_size];
        let mut sector = (pos / SECTOR_SIZE as u64) as usize;
        let mut offset = (pos % SECTOR_SIZE as u64) as usize;
        // Serialize the entire request. Dropping the guard between the read
        // and write of a partial sector could lose an adjacent writer's data.
        let mut driver = self.driver.lock();
        while !data.is_empty() {
            if offset == 0 && data.len() >= SECTOR_SIZE {
                let count = data.len() / SECTOR_SIZE;
                let (full, tail) = data.split_at(count * SECTOR_SIZE);
                driver
                    .write_blocks(sector, full)
                    .map_err(|e| IOError::kind(&e))?;
                sector += count;
                data = tail;
            } else {
                let mut block = [0; SECTOR_SIZE];
                let len = min(SECTOR_SIZE - offset, data.len());
                driver
                    .read_blocks(sector, &mut block)
                    .map_err(|e| IOError::kind(&e))?;
                block[offset..offset + len].copy_from_slice(&data[..len]);
                driver
                    .write_blocks(sector, &block)
                    .map_err(|e| IOError::kind(&e))?;
                sector += 1;
                offset = 0;
                data = &data[len..];
            }
        }
        Ok(total_write_size)
    }

    fn capacity(&self) -> Result<u64, ErrorKind> {
        let driver = self.driver.lock();
        Ok(driver.capacity())
    }

    fn sector_size(&self) -> Result<u16, ErrorKind> {
        let driver = self.driver.lock();
        Ok(driver.sector_size())
    }

    fn sync(&self) -> Result<(), ErrorKind> {
        let mut driver = self.driver.lock();
        match driver.flush() {
            Ok(_) => Ok(()),
            Err(error) => Err(embedded_io::Error::kind(&error)),
        }
    }
}

#[cfg(test)]
mod block_tests {
    use super::*;
    use blueos_test_macro::test;

    #[derive(Debug)]
    struct TestError;

    impl embedded_io::Error for TestError {
        fn kind(&self) -> ErrorKind {
            ErrorKind::Other
        }
    }

    struct CapacityDriver(u64);

    impl ErrorType for CapacityDriver {
        type Error = TestError;
    }

    impl BlockDriverOps for CapacityDriver {
        fn capacity(&self) -> u64 {
            self.0
        }

        fn sector_size(&self) -> u16 {
            2
        }

        fn read_blocks(&mut self, _block_id: usize, _buf: &mut [u8]) -> Result<(), Self::Error> {
            Ok(())
        }

        fn write_blocks(&mut self, _block_id: usize, _buf: &[u8]) -> Result<(), Self::Error> {
            Ok(())
        }

        fn flush(&mut self) -> Result<(), Self::Error> {
            Ok(())
        }
    }

    #[test]
    fn partial_writes_preserve_adjacent_bytes() {
        use crate::{scheduler, sync, thread, time::Tick};
        use core::sync::atomic::{AtomicUsize, Ordering};
        struct Ram {
            bytes: [u8; 4],
            start: core::cell::Cell<Option<Arc<AtomicUsize>>>,
        }
        impl ErrorType for Ram {
            type Error = TestError;
        }
        impl BlockDriverOps for Ram {
            fn capacity(&self) -> u64 {
                1
            }
            fn sector_size(&self) -> u16 {
                4
            }
            fn read_blocks(&mut self, i: usize, buf: &mut [u8]) -> Result<(), Self::Error> {
                assert_eq!(i, 0);
                buf.copy_from_slice(&self.bytes);
                if let Some(start) = self.start.take() {
                    // Let the peer queue its write while the first snapshot is live.
                    start.store(1, Ordering::Release);
                    sync::wake(&start);
                    scheduler::suspend_me_for::<()>(Tick(2), None);
                }
                Ok(())
            }
            fn write_blocks(&mut self, i: usize, buf: &[u8]) -> Result<(), Self::Error> {
                assert_eq!(i, 0);
                self.bytes.copy_from_slice(buf);
                Ok(())
            }
            fn flush(&mut self) -> Result<(), Self::Error> {
                Ok(())
            }
        }
        let start = Arc::new(AtomicUsize::new(0));
        let ram = Ram {
            bytes: [0; 4],
            start: core::cell::Cell::new(Some(start.clone())),
        };
        let block = Arc::new(Block::<TestError, 4>::new("ram", ram).unwrap());
        let peer = block.clone();
        let done = Arc::new(AtomicUsize::new(0));
        let finished = done.clone();
        thread::spawn(move || {
            sync::wait_until(1, &start);
            assert_eq!(peer.write(1, &[2], false), Ok(1));
            finished.store(1, Ordering::Release);
            sync::wake(&finished);
        })
        .unwrap();
        assert_eq!(block.write(0, &[1], false), Ok(1));
        sync::wait_until(1, &done);
        let mut bytes = [0; 4];
        assert_eq!(block.read(0, &mut bytes, false), Ok(4));
        assert_eq!(bytes, [1, 2, 0, 0]);
    }

    #[test]
    fn test_block_new_rejects_total_size_overflow() {
        let driver = CapacityDriver(u64::MAX);
        let result = Block::<TestError, 2>::new("overflow", driver);
        assert_eq!(result.err(), Some(ErrorKind::InvalidInput));
    }
}

#[cfg(enable_block)]
#[cfg(test)]
mod flash_tests {
    use super::*;
    use crate::drivers::flash::{spi_flash::FlashBlockError, spi_flash_cmd::FlashError};
    use blueos_test_macro::test;
    use embedded_hal::spi::ErrorKind as SpiErrorKind;
    use embedded_io::Error as IOError;

    #[test]
    fn test_flash_error_spi_maps_to_other() {
        let err = BlockError::Driver(FlashBlockError::Flash(FlashError::Spi(SpiErrorKind::Other)));
        assert_eq!(IOError::kind(&err), ErrorKind::Other);
    }

    #[test]
    fn test_flash_error_not_ready_maps_to_other() {
        let err = BlockError::Driver(FlashBlockError::Flash(FlashError::NotReady));
        assert_eq!(IOError::kind(&err), ErrorKind::Other);
    }

    #[test]
    fn test_flash_error_jedec_mismatch_maps_to_not_found() {
        let err = BlockError::Driver(FlashBlockError::Flash(FlashError::JedecMismatch {
            expected: 0xEF4018,
            got: 0x000000,
        }));
        assert_eq!(IOError::kind(&err), ErrorKind::NotFound);
    }

    #[test]
    fn test_flash_error_write_enable_failed_maps_to_other() {
        let err = BlockError::Driver(FlashBlockError::Flash(FlashError::WriteEnableFailed));
        assert_eq!(IOError::kind(&err), ErrorKind::Other);
    }

    #[test]
    fn test_flash_error_timeout_maps_to_timed_out() {
        let err = BlockError::Driver(FlashBlockError::Flash(FlashError::Timeout));
        assert_eq!(IOError::kind(&err), ErrorKind::TimedOut);
    }

    #[test]
    fn test_flash_error_addr_overflow_maps_to_invalid_input() {
        let err = BlockError::Driver(FlashBlockError::Flash(FlashError::AddrOverflow {
            addr: 0x01000000,
        }));
        assert_eq!(IOError::kind(&err), ErrorKind::InvalidInput);
    }

    #[test]
    fn test_flash_error_invalid_param_maps_to_invalid_input() {
        let err = BlockError::Driver(FlashBlockError::Flash(FlashError::InvalidParam("test")));
        assert_eq!(IOError::kind(&err), ErrorKind::InvalidInput);
    }
}

#[cfg(virtio)]
#[cfg(test)]
mod tests {
    use super::*;
    use blueos_infra::no_let_underscore::IgnoreResult;
    use blueos_test_macro::test;
    use semihosting::println;

    fn test_virtio_block_read_write(write_size: usize, pos: usize) {
        let block_device = DeviceManager::get().get_block_device(VIRTUAL_STORAGE_NAME);
        if let Some(block_device) = block_device {
            let first_sector = pos / SECTOR_SIZE;
            let last_sector = (pos + write_size) / SECTOR_SIZE;
            // Fill the fist and last sector with other content
            let mut to_write_first_sector = vec![1u8; pos - first_sector * SECTOR_SIZE];
            block_device
                .write(
                    (first_sector * SECTOR_SIZE) as u64,
                    to_write_first_sector.as_slice(),
                    false,
                )
                .ignore_result();
            let mut to_write_last_sector = vec![2u8; (last_sector + 1) * SECTOR_SIZE - pos];
            block_device
                .write(
                    (pos + write_size) as u64,
                    to_write_last_sector.as_slice(),
                    false,
                )
                .ignore_result();

            // Check the contents of the location being written
            let to_write = vec![99u8; write_size];
            block_device
                .write(pos as u64, to_write.as_slice(), false)
                .ignore_result();
            let mut to_read = vec![0u8; write_size];
            block_device
                .read(pos as u64, to_read.as_mut_slice(), false)
                .ignore_result();
            debug_assert!(to_write == to_read);

            // Check that the impact of a write operation does not exceed its expected scope
            let mut to_read_first_sector = vec![3u8; pos - first_sector * SECTOR_SIZE];
            block_device
                .read(
                    (first_sector * SECTOR_SIZE) as u64,
                    to_read_first_sector.as_mut_slice(),
                    false,
                )
                .ignore_result();
            let mut to_read_last_sector = vec![4u8; (last_sector + 1) * SECTOR_SIZE - pos];
            block_device
                .read(
                    (pos + write_size) as u64,
                    to_read_last_sector.as_mut_slice(),
                    false,
                )
                .ignore_result();
            debug_assert_eq!(to_write_first_sector, to_read_first_sector);
            debug_assert_eq!(to_write_last_sector, to_read_last_sector);
        }
    }

    #[test]
    fn test_block_device_read_write() {
        // an aligned sector
        test_virtio_block_read_write(SECTOR_SIZE, SECTOR_SIZE * 10);
        // aligned sectors
        test_virtio_block_read_write(SECTOR_SIZE * 2, SECTOR_SIZE * 10);
        test_virtio_block_read_write(SECTOR_SIZE * 4, SECTOR_SIZE * 10);
        // an unaligned sector
        test_virtio_block_read_write(SECTOR_SIZE / 2, SECTOR_SIZE * 10 + SECTOR_SIZE / 3);
        test_virtio_block_read_write(SECTOR_SIZE / 2, SECTOR_SIZE * 10);
        test_virtio_block_read_write(SECTOR_SIZE / 2, SECTOR_SIZE * 10 + SECTOR_SIZE / 2);
        // unaligned sectors
        test_virtio_block_read_write(
            SECTOR_SIZE + SECTOR_SIZE / 2,
            SECTOR_SIZE * 10 + SECTOR_SIZE / 3,
        );
        test_virtio_block_read_write(
            SECTOR_SIZE * 3 + SECTOR_SIZE / 3,
            SECTOR_SIZE * 10 + SECTOR_SIZE / 3,
        );
        test_virtio_block_read_write(SECTOR_SIZE * 3 + SECTOR_SIZE / 3, SECTOR_SIZE * 10);
        test_virtio_block_read_write(
            SECTOR_SIZE * 3 + SECTOR_SIZE / 2,
            SECTOR_SIZE * 10 + SECTOR_SIZE / 2,
        );
    }
}
