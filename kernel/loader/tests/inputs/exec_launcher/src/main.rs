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

//! `exec_launcher` — a one-shot userspace program whose sole purpose is to
//! exercise the `execve` syscall end-to-end.
//!
//! The kernel cold-starts this binary as pid 1 (see `process::init::init_user_app`).
//! On entry it issues `execve("/fat/exec_app.elf", ["exec_app"], NULL)` from
//! EL0. On success the syscall never returns: `execve_impl` rebuilds the
//! address space from `/fat/exec_app.elf` and overwrites this thread's saved
//! context so the syscall-return path erets straight into `exec_app`'s
//! `_start`. `exec_app` then computes its result and exits via `ExitThread`.
//!
//! Reaching the spin loop below means `execve` returned a negative errno —
//! the failure is observable as the absence of `exec_app`'s `user retired`
//! log rather than an opaque fault.

#![no_main]
#![no_std]

use blueos_header::syscalls::NR::Execve;
use blueos_scal::bk_syscall;
use core::ptr::addr_of;

// All execve arguments live in static storage so their addresses are stable
// for the kernel to read from this (the old) address space before the swap.
// `PATH` and `ARGV0` are NUL-terminated C strings; `ARGV` is a NULL-terminated
// array of `char *` (here `["exec_app", NULL]`); `envp` is passed as NULL.
#[used]
static PATH: [u8; 18] = *b"/fat/exec_app.elf\0";
#[used]
static ARGV0: [u8; 9] = *b"exec_app\0";
#[used]
static mut ARGV: [*const u8; 2] = [core::ptr::null(); 2];

#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    // SAFETY: `_start` runs once on the single initial thread before any other
    // code in this image, so the `static mut ARGV` write has no concurrent
    // accessor. All arguments point into `static` storage with stable addresses
    // that remain valid until `Execve` swaps the address space, `ARGV` is
    // NUL-terminated (`[ptr, null]`), and the syscall only reads them.
    unsafe {
        ARGV[0] = addr_of!(ARGV0) as *const u8;
        let path = addr_of!(PATH) as *const u8;
        let argv = addr_of!(ARGV) as *const *const u8;
        let envp: *const *const u8 = core::ptr::null();
        bk_syscall!(Execve, path as usize, argv as usize, envp as usize);
    }
    unreachable!("execve should not return");
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    loop {
        core::hint::spin_loop();
    }
}
