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

#[inline]
pub fn do_brk(heap_end: usize) -> isize {
    let Some(process) = crate::process::current_process() else {
        return 0;
    };
    process.address_space().set_brk(heap_end) as isize
}

#[inline]
pub fn handle_context(ctx: &Context) -> usize {
    map_args!(ctx.args, 0, val, usize);
    do_brk(val) as usize
}
