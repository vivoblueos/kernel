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

const PROT_READ: usize = 0x1;
const PROT_WRITE: usize = 0x2;
const PROT_EXEC: usize = 0x4;
const PROT_MASK: usize = PROT_READ | PROT_WRITE | PROT_EXEC;
const MAP_SHARED: usize = 0x01;
const MAP_PRIVATE: usize = 0x02;
const MAP_FIXED: usize = 0x10;
const MAP_ANONYMOUS: usize = 0x20;
const MAP_NORESERVE: usize = 0x4000;
const MAP_POPULATE: usize = 0x8000;
const MAP_STACK: usize = 0x20000;
const MAP_FIXED_NOREPLACE: usize = 0x100000;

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
    if length == 0 || prot & !PROT_MASK != 0 || offset < 0 {
        return -(libc::EINVAL as isize);
    }
    if flags & (MAP_FIXED | MAP_FIXED_NOREPLACE) == (MAP_FIXED | MAP_FIXED_NOREPLACE) {
        return -(libc::EINVAL as isize);
    }
    let known_flags = MAP_SHARED
        | MAP_PRIVATE
        | MAP_FIXED
        | MAP_ANONYMOUS
        | MAP_NORESERVE
        | MAP_POPULATE
        | MAP_STACK
        | MAP_FIXED_NOREPLACE;
    if flags & !known_flags != 0 {
        return -(libc::EINVAL as isize);
    }
    match flags & (MAP_SHARED | MAP_PRIVATE) {
        MAP_PRIVATE => {}
        MAP_SHARED => return -(libc::ENOSYS as isize),
        _ => return -(libc::EINVAL as isize),
    }
    let anonymous = flags & MAP_ANONYMOUS != 0;
    if (anonymous && offset != 0)
        || (!anonymous && !(offset as usize).is_multiple_of(page))
        || prot & (PROT_WRITE | PROT_EXEC) == (PROT_WRITE | PROT_EXEC)
    {
        return -(libc::EINVAL as isize);
    }
    let Some(mapped_len) = length.checked_add(page - 1).map(|n| n & !(page - 1)) else {
        return -(libc::ENOMEM as isize);
    };

    let mut mem_flags = MemFlags::USER;
    if prot & (PROT_READ | PROT_WRITE | PROT_EXEC) != 0 {
        // AArch64 user mappings require READ for writable or executable leaves.
        mem_flags |= MemFlags::READ;
    }
    if prot & PROT_WRITE != 0 {
        mem_flags |= MemFlags::WRITE;
    }
    if prot & PROT_EXEC != 0 {
        mem_flags |= MemFlags::EXECUTE;
    }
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
    let placement = if flags & (MAP_FIXED | MAP_FIXED_NOREPLACE) != 0 {
        if addr < aspace.mmap_min() {
            return -(libc::EINVAL as isize);
        }
        Placement::Fixed {
            start: addr,
            replace: flags & MAP_FIXED != 0,
        }
    } else {
        Placement::Hint((addr != 0).then_some(addr & !(page - 1)))
    };
    let vma = match aspace.map_private(placement, mapped_len, mem_flags, backing) {
        Ok(vma) => vma,
        Err(error) => return error.to_errno() as isize,
    };
    if flags & MAP_POPULATE != 0 && prot != 0 {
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
