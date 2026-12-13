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

//! `exit(2)`: terminate the calling thread.
//!
//! The kernel has no thread group `exit_group` semantics yet, so this ends the
//! calling thread exactly like the native `ExitThread` syscall: the scheduler
//! retires it and never returns here. A pure `exit` from the first user process
//! is the normal end of the boot payload, and without this entry the call fell
//! through the Linux ABI table and the program spun in its panic handler.

use crate::syscall_handlers::Context;

#[inline]
pub fn do_exit(code: i32) -> ! {
    let _ = code;
    crate::scheduler::retire_me();
    unreachable!("retire_me() must not return to the exiting thread")
}

#[inline]
pub fn handle_context(ctx: &Context) -> usize {
    map_args!(ctx.args, 0, code, i32);
    do_exit(code)
}
