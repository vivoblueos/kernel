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

use crate::syscall_handlers::Context;
use bitflags::bitflags;

// The `mmap` ABI below mirrors glibc's Linux definitions in
// `sysdeps/unix/sysv/linux/bits/mman-linux.h` and
// `sysdeps/unix/sysv/linux/bits/mman-map-flags-generic.h`, which AArch64 and
// RISC-V 64 share. Keep the values in step with those headers.

bitflags! {
    /// Memory protection bits requested through `mmap`'s `prot` argument.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct ProtFlags: usize {
        const PROT_NONE = 0x0;
        const PROT_READ = 0x1;
        const PROT_WRITE = 0x2;
        const PROT_EXEC = 0x4;
        const PROT_GROWSDOWN = 0x0100_0000;
        const PROT_GROWSUP = 0x0200_0000;

        /// Bits this kernel honors. `PROT_GROWSDOWN` and `PROT_GROWSUP` are
        /// defined by the ABI but not implemented.
        const SUPPORTED = Self::PROT_READ.bits() | Self::PROT_WRITE.bits() | Self::PROT_EXEC.bits();
    }
}

bitflags! {
    /// `mmap` flags.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct MmapFlags: usize {
        const MAP_SHARED = 0x01;
        const MAP_PRIVATE = 0x02;
        const MAP_SHARED_VALIDATE = 0x03;
        const MAP_DROPPABLE = 0x08;
        const MAP_FIXED = 0x10;
        const MAP_ANONYMOUS = 0x20;
        const MAP_GROWSDOWN = 0x0100;
        const MAP_DENYWRITE = 0x0800;
        const MAP_EXECUTABLE = 0x1000;
        const MAP_LOCKED = 0x2000;
        const MAP_NORESERVE = 0x4000;
        const MAP_POPULATE = 0x8000;
        const MAP_NONBLOCK = 0x1_0000;
        const MAP_STACK = 0x2_0000;
        const MAP_HUGETLB = 0x4_0000;
        const MAP_SYNC = 0x8_0000;
        const MAP_FIXED_NOREPLACE = 0x10_0000;

        /// Bits this kernel honors. The remaining ABI flags are defined but
        /// not implemented, so passing them is rejected.
        const SUPPORTED = Self::MAP_SHARED.bits()
            | Self::MAP_PRIVATE.bits()
            | Self::MAP_FIXED.bits()
            | Self::MAP_ANONYMOUS.bits()
            | Self::MAP_NORESERVE.bits()
            | Self::MAP_POPULATE.bits()
            | Self::MAP_STACK.bits()
            | Self::MAP_FIXED_NOREPLACE.bits();

        /// `MAP_SHARED` and `MAP_PRIVATE` are mutually exclusive and exactly
        /// one of them is required.
        const MAP_TYPE_MASK = Self::MAP_SHARED.bits() | Self::MAP_PRIVATE.bits();
        const MAP_FIXED_MASK = Self::MAP_FIXED.bits() | Self::MAP_FIXED_NOREPLACE.bits();
    }
}

impl ProtFlags {
    /// Parse `prot`, rejecting any bit this kernel does not implement.
    fn from_prot(prot: usize) -> Option<Self> {
        let prot = Self::from_bits(prot)?;
        Self::SUPPORTED.contains(prot).then_some(prot)
    }
}

impl From<ProtFlags> for crate::mm::MemFlags {
    fn from(prot: ProtFlags) -> Self {
        let mut flags = Self::USER;
        if !prot.is_empty() {
            // AArch64 user mappings require READ for writable or executable leaves.
            flags |= Self::READ;
        }
        if prot.contains(ProtFlags::PROT_WRITE) {
            flags |= Self::WRITE;
        }
        if prot.contains(ProtFlags::PROT_EXEC) {
            flags |= Self::EXECUTE;
        }
        flags
    }
}

impl MmapFlags {
    /// Parse `flags`, rejecting any bit this kernel does not implement.
    fn from_flags(flags: usize) -> Option<Self> {
        let flags = Self::from_bits(flags)?;
        Self::SUPPORTED.contains(flags).then_some(flags)
    }
}

fn finish_mapping(
    aspace: &crate::mm::address_space::AddressSpace,
    start: usize,
    len: usize,
    data: Option<&[u8]>,
    populate: bool,
) -> isize {
    if (data.is_some() || populate)
        && aspace
            .populate_anonymous(start, len, data.unwrap_or(&[]))
            .is_err()
    {
        if let Err(error) = aspace.unmap_anonymous(start, len) {
            log::warn!("mmap rollback failed for {start:#x}+{len:#x}: {error:?}");
        }
        return -(libc::ENOMEM as isize);
    }
    start as isize
}

#[inline]
pub fn do_mmap(
    addr: usize,
    length: usize,
    prot: usize,
    flags: usize,
    fd: i32,
    offset: isize,
) -> isize {
    use crate::mm::{address_space::MMAP_MIN_DEFAULT, MemFlags};

    let Some(process) = crate::process::current_process() else {
        return -(libc::EPERM as isize);
    };
    let page = MMAP_MIN_DEFAULT;
    let (Some(prot), Some(flags)) = (ProtFlags::from_prot(prot), MmapFlags::from_flags(flags))
    else {
        return -(libc::EINVAL as isize);
    };
    if length == 0 || offset < 0 {
        return -(libc::EINVAL as isize);
    }
    if flags.contains(MmapFlags::MAP_FIXED_MASK) {
        return -(libc::EINVAL as isize);
    }
    match flags.intersection(MmapFlags::MAP_TYPE_MASK) {
        MmapFlags::MAP_PRIVATE => {}
        MmapFlags::MAP_SHARED => return -(libc::ENOSYS as isize),
        _ => return -(libc::EINVAL as isize),
    }
    let anonymous = flags.contains(MmapFlags::MAP_ANONYMOUS);
    if (anonymous && offset != 0)
        || (!anonymous && !(offset as usize).is_multiple_of(page))
        || prot.contains(ProtFlags::PROT_WRITE | ProtFlags::PROT_EXEC)
    {
        return -(libc::EINVAL as isize);
    }
    let Some(mapped_len) = length.checked_add(page - 1).map(|n| n & !(page - 1)) else {
        return -(libc::ENOMEM as isize);
    };

    let mem_flags = MemFlags::from(prot);
    let aspace = process.address_space();
    let file_data: Option<alloc::vec::Vec<u8>> = if anonymous {
        None
    } else {
        #[cfg(enable_vfs)]
        {
            let file_ops = process.fd_manager().irqsave_lock().get_file_ops(fd);
            let Some(file_ops) = file_ops else {
                return -(libc::EBADF as isize);
            };
            let Some(file) = file_ops.as_ref().downcast_ref::<crate::vfs::File>() else {
                return -(libc::ENODEV as isize);
            };
            let Some(file_end) = (offset as u64).checked_add(length as u64) else {
                return -(libc::EINVAL as isize);
            };
            match file.file_len() {
                Ok(file_len) if file_end <= file_len => {}
                Ok(_) => return -(libc::EINVAL as isize),
                Err(error) => return error.to_errno() as isize,
            }
            // Stage only the requested file bytes. populate_anonymous zeroes
            // all mapped_len bytes before copying this buffer into the mapping.
            let mut bytes = alloc::vec::Vec::new();
            if bytes.try_reserve_exact(length).is_err() {
                return -(libc::ENOMEM as isize);
            }
            bytes.resize(length, 0);
            let mut read = 0;
            while read < length {
                match file.read_at((offset as u64) + read as u64, &mut bytes[read..]) {
                    Ok(0) => return -(libc::EIO as isize),
                    Ok(count) => read += count,
                    Err(error) => return error.to_errno() as isize,
                }
            }
            Some(bytes)
        }
        #[cfg(not(enable_vfs))]
        {
            let _ = fd;
            return -(libc::ENOSYS as isize);
        }
    };
    let initial_data = if prot.is_empty() {
        None
    } else {
        file_data.as_deref()
    };
    let populate = flags.contains(MmapFlags::MAP_POPULATE) && !prot.is_empty();
    let replace = flags.contains(MmapFlags::MAP_FIXED);
    let fixed = flags.intersects(MmapFlags::MAP_FIXED_MASK);
    if fixed && !addr.is_multiple_of(page) {
        return -(libc::EINVAL as isize);
    }
    let hinted = if addr == 0 {
        None
    } else {
        Some(addr & !(page - 1))
    };
    if fixed {
        let Some(start) = hinted else {
            return -(libc::EINVAL as isize);
        };
        if start < aspace.mmap_min()
            || start
                .checked_add(mapped_len)
                .is_none_or(|end| end > aspace.user_end())
        {
            return -(libc::EINVAL as isize);
        }
        match aspace.reserve_anonymous_fixed(start, mapped_len, mem_flags, replace) {
            Ok(()) => finish_mapping(aspace, start, mapped_len, initial_data, populate),
            Err(error) => error.to_errno() as isize,
        }
    } else if let Some(start) = hinted.filter(|start| {
        start
            .checked_add(mapped_len)
            .is_some_and(|end| end <= aspace.user_end())
    }) {
        if aspace
            .reserve_anonymous(start, start + mapped_len, mem_flags)
            .is_ok()
        {
            return finish_mapping(aspace, start, mapped_len, initial_data, populate);
        }
        match aspace.reserve_anonymous_auto(mapped_len, mem_flags) {
            Ok(start) => finish_mapping(aspace, start, mapped_len, initial_data, populate),
            Err(error) => error.to_errno() as isize,
        }
    } else {
        match aspace.reserve_anonymous_auto(mapped_len, mem_flags) {
            Ok(start) => finish_mapping(aspace, start, mapped_len, initial_data, populate),
            Err(error) => error.to_errno() as isize,
        }
    }
}

#[inline]
pub fn handle_context(ctx: &Context) -> usize {
    map_args!(ctx.args, 0, addr, usize);
    map_args!(ctx.args, 1, length, usize);
    map_args!(ctx.args, 2, prot, usize);
    map_args!(ctx.args, 3, flags, usize);
    map_args!(ctx.args, 4, fd, i32);
    map_args!(ctx.args, 5, offset, isize);
    do_mmap(addr, length, prot, flags, fd, offset) as usize
}
