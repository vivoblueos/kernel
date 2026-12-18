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

#[inline]
pub fn do_mmap(
    addr: usize,
    length: usize,
    prot: usize,
    flags: usize,
    fd: i32,
    offset: isize,
) -> isize {
    use crate::mm::{
        address_space::{vma::MemoryBackend, Placement, MMAP_MIN_DEFAULT},
        page_fault::{FaultAccess, PageFaultInfo, PageFaultKind},
        MemFlags, VirtualAddress,
    };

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
    let backing = if anonymous {
        MemoryBackend::Anonymous
    } else {
        #[cfg(enable_vfs)]
        {
            let Some(ops) = process.fd_manager().irqsave_lock().get_file_ops(fd) else {
                return -(libc::EBADF as isize);
            };
            let Some(file) = ops.downcast_ref::<crate::vfs::File>() else {
                return -(libc::ENODEV as isize);
            };
            match file.mapping_source() {
                Ok(source) => MemoryBackend::File {
                    source,
                    offset: offset as usize,
                },
                Err(error) => return error.to_errno() as isize,
            }
        }
        #[cfg(not(enable_vfs))]
        {
            let _ = fd;
            return -(libc::ENOSYS as isize);
        }
    };
    let placement = if flags.intersects(MmapFlags::MAP_FIXED_MASK) {
        if addr < aspace.mmap_min() {
            return -(libc::EINVAL as isize);
        }
        Placement::Fixed {
            start: addr,
            replace: flags.contains(MmapFlags::MAP_FIXED),
        }
    } else {
        Placement::Hint((addr != 0).then_some(addr & !(page - 1)))
    };
    let vma = match aspace.map_private(placement, mapped_len, mem_flags, backing) {
        Ok(vma) => vma,
        Err(error) => return error.to_errno() as isize,
    };
    if flags.contains(MmapFlags::MAP_POPULATE) && !prot.is_empty() {
        // Prefaulting is best effort. Later access retries any unpopulated page.
        for base in (vma.start()..vma.end()).step_by(page) {
            let fault = PageFaultInfo {
                access: FaultAccess::Read,
                fault_address: Some(VirtualAddress::new(base)),
                kind: Some(PageFaultKind::Translation),
                level: None,
            };
            if aspace.resolve_page_fault(&fault).is_err() {
                break;
            }
        }
    }
    vma.start() as isize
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
