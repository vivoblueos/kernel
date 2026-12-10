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
    let initial_data = if prot == 0 {
        None
    } else {
        file_data.as_deref()
    };
    let populate = flags & MAP_POPULATE != 0 && prot != 0;
    let replace = flags & MAP_FIXED != 0;
    let fixed = replace || flags & MAP_FIXED_NOREPLACE != 0;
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
