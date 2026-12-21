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

#[cfg(all(enable_process, paging))]
pub(super) mod sys_brk;
#[cfg(all(enable_process, paging))]
pub(super) mod sys_mmap;
#[cfg(all(enable_process, paging))]
pub(super) mod sys_munmap;

#[cfg(not(all(enable_process, paging)))]
pub(super) use unsupported::{self as sys_brk, self as sys_mmap, self as sys_munmap};

#[cfg(not(all(enable_process, paging)))]
pub(super) mod unsupported {
    use crate::syscall_handlers::Context;

    pub fn handle_context(_ctx: &Context) -> usize {
        -(libc::ENOSYS as isize) as usize
    }
}
