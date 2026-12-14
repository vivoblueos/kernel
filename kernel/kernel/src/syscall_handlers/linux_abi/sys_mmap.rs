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

//! Anonymous `mmap` — reserves a virtual-address range without backing pages.
//!
//! File-backed mappings are deliberately unsupported and return `EINVAL`;
//! the demand-paging path only allocates zero-filled frames for anonymous
//! VMAs.  This is the minimal POSIX subset required by the fork+COW path.

use crate::syscall_handlers::Context;

// --- Linux mmap constants (RV64 ABI). ---
const PROT_NONE: usize = 0;
const PROT_READ: usize = 1;
const PROT_WRITE: usize = 2;
const PROT_EXEC: usize = 4;

const MAP_PRIVATE: usize = 2;
const MAP_ANONYMOUS: usize = 0x20;
const MAP_FIXED: usize = 0x10;

const MAP_FAILED: isize = -1;

#[inline]
pub fn do_mmap(
    addr: usize,
    length: usize,
    prot: usize,
    flags: usize,
    fd: i32,
    _offset: isize,
) -> isize {
    use crate::{
        error,
        mm::{address_space::MMAP_MIN_DEFAULT, MemFlags},
        scheduler,
    };

    // --- Only anonymous mappings are supported right now. ---
    if fd != -1 || flags & MAP_ANONYMOUS == 0 || flags & MAP_PRIVATE == 0 {
        return error::code::EINVAL.to_errno() as isize;
    }

    // --- Length must be page-aligned and non-zero. ---
    let page_size = MMAP_MIN_DEFAULT;
    if length == 0 || length & (page_size - 1) != 0 {
        return error::code::EINVAL.to_errno() as isize;
    }

    // --- Translate `prot` into kernel `MemFlags`. ---
    if prot == PROT_NONE {
        return error::code::EINVAL.to_errno() as isize;
    }
    let mut kflags = MemFlags::ANONYMOUS;
    if prot & PROT_READ != 0 {
        kflags |= MemFlags::READ;
    }
    if prot & PROT_WRITE != 0 {
        kflags |= MemFlags::WRITE;
    }
    if prot & PROT_EXEC != 0 {
        kflags |= MemFlags::EXECUTE;
    }

    let thread = scheduler::current_thread_ref();
    let proc = match thread.process() {
        Some(p) => p,
        None => return error::code::EINVAL.to_errno() as isize,
    };

    // Pick a VA.  MAP_FIXED forces `addr` (after page-align); otherwise
    // `reserve(start, end, flags)` already auto-allows any page-aligned start
    // ≥ mmap_min, so we use `mmap_min` here.
    let aspace = proc.address_space();
    let start = if flags & MAP_FIXED != 0 {
        let aligned = addr & !(page_size - 1);
        if aligned != addr {
            return error::code::EINVAL.to_errno() as isize;
        }
        aligned
    } else {
        aspace.mmap_min()
    };
    let end = match start.checked_add(length) {
        Some(e) => e,
        None => return error::code::EINVAL.to_errno() as isize,
    };

    match aspace.reserve(start, end, kflags) {
        Ok(_vma) => start as isize,
        Err(e) => {
            crate::kearly_println!(
                "sys_mmap: reserve failed (start=0x{:x}, len=0x{:x}, flags={:x}): {:?}",
                start,
                length,
                kflags.bits(),
                e,
            );
            MAP_FAILED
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
