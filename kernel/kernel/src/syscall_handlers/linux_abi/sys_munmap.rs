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

//! `munmap` — release a virtual-address range and its backing pages.
//!
//! Delegates to `AddressSpace::release_range`, which drops VMA entries,
//! clears present PTEs and decrements each frame's COW refcount before
//! returning it to the buddy pool (or skipping free if the frame is still
//! shared with a sibling address space).

use crate::syscall_handlers::Context;

#[inline]
pub fn do_munmap(addr: usize, length: usize) -> isize {
    use crate::{error, mm::address_space::MMAP_MIN_DEFAULT, scheduler};

    let page_size = MMAP_MIN_DEFAULT;
    if length == 0 || length & (page_size - 1) != 0 || addr & (page_size - 1) != 0 {
        return error::code::EINVAL.to_errno() as isize;
    }

    let thread = scheduler::current_thread_ref();
    let proc = match thread.process() {
        Some(p) => p,
        None => return error::code::EINVAL.to_errno() as isize,
    };

    match proc.address_space().release_range(addr, length) {
        Ok(()) => 0,
        Err(e) => e.to_errno() as isize,
    }
}

#[inline]
pub fn handle_context(ctx: &Context) -> usize {
    map_args!(ctx.args, 0, addr, usize);
    map_args!(ctx.args, 1, length, usize);
    do_munmap(addr, length) as usize
}
