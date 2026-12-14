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

#![no_main]
#![no_std]

#[cfg(all(not(loader_test_exec), not(linux_abi_payload)))]
use blueos_header::syscalls::NR::{ExitThread, GetPid, Wait4};
#[cfg(not(loader_test_exec))]
use blueos_scal::bk_syscall;
use core::ptr::{addr_of, addr_of_mut};

const INITIAL_VALUE: u32 = 0x1357_2468;
const WRITTEN_VALUE: u32 = 0x89ab_cdef;
#[used]
static mut INITIALIZED: u32 = INITIAL_VALUE;

#[used]
static mut ZEROED: u32 = 0;
#[unsafe(no_mangle)]
pub extern "C" fn _start() -> u32 {
    unsafe {
        #[cfg(all(target_arch = "riscv64", not(loader_test_exec), not(linux_abi_payload)))]
        fork_smoke();

        let initialized = addr_of!(INITIALIZED).read_volatile();
        let zeroed = addr_of!(ZEROED).read_volatile();
        let result = if initialized != INITIAL_VALUE || zeroed != 0 {
            0
        } else {
            addr_of_mut!(ZEROED).write_volatile(WRITTEN_VALUE);
            initialized ^ addr_of!(ZEROED).read_volatile()
        };
        // Two link-time flavours of this fixture exit differently:
        //
        // * `boot_exec_app` is the first user process embedded in the kernel.
        //   The kernel forges its initial user context without a meaningful
        //   LR, so a plain `ret` would fault fetching at VA 0. Terminate
        //   through the kernel's syscall interface instead; the result rides
        //   in x0 for the kernel-side exit handler.
        // * `loader_test_app` is invoked by the loader integration test as an
        //   ordinary `extern "C" fn() -> u32` and its return value is asserted
        //   against EXPECTED_RESULT. The test thread is the kernel's own test
        //   runner, so it must not exit itself; return normally instead.
        #[cfg(loader_test_exec)]
        {
            result
        }
        #[cfg(not(loader_test_exec))]
        {
            exit_thread(result)
        }
    }
}

/// Fork + waitpid proof for the RV64 boot payload.
///
/// The child returns from `Fork` with `a0 = 0`, then exits with a distinct
/// status (0x464f52 = "FOR"). The parent observes a positive PID, blocks in
/// `Wait4` until the child commits zombie, then exits with its own status
/// (0x465041 = "FPA"). The checker asserts both lines arrived — which now
/// *requires* the parent's wait to wake on the child's zombie transition.
#[cfg(all(target_arch = "riscv64", not(loader_test_exec), not(linux_abi_payload)))]
fn fork_smoke() {
    use blueos_header::syscalls::NR::Fork;

    let pid = bk_syscall!(Fork) as isize;
    if pid < 0 {
        exit_thread(0x46_0000u32.wrapping_add((-pid) as u32));
    }
    if pid == 0 {
        // Child: announce we resumed with a0 = 0, then exit.
        let _ = bk_syscall!(GetPid);
        exit_thread(0x46_4f52); // "FOR"
    }
    // Parent: wait for the child to commit zombie, then reap.
    let mut status: u32 = 0;
    let waited = bk_syscall!(
        Wait4,
        pid as usize,
        core::ptr::addr_of_mut!(status) as usize,
        0usize,
        0usize
    ) as isize;
    if waited < 0 || waited != pid as isize {
        exit_thread(0x57_0000u32.wrapping_add(((-waited) as u32) & 0xFFFF));
    }
    exit_thread(0x46_5041); // "FPA"
}

/// Terminate the thread with the `NR::ExitThread` syscall, issued from EL0
/// through `blueos_scal`'s `bk_syscall!` (the `svc` lives in
/// `platform::syscall1`, the single sanctioned trap site).
///
/// Only built for `boot_exec_app`; the `loader_test_app` flavour must return
/// to the caller instead (see `_start`).
///
/// Under `linux_abi` the kernel routes Linux syscall numbers only
/// (`exit` = 93) and does not dispatch the BlueOS numbering, so the payload
/// issues the Linux number there. Both paths end the calling thread.
#[cfg(not(loader_test_exec))]
fn exit_thread(result: u32) -> ! {
    #[cfg(not(linux_abi_payload))]
    bk_syscall!(ExitThread, result as usize);
    #[cfg(linux_abi_payload)]
    bk_syscall!(93usize, result as usize);
    unreachable!("exit should not return");
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    loop {
        core::hint::spin_loop();
    }
}
