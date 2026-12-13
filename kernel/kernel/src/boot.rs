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

#[cfg(kernel_async)]
use crate::asynk;
#[cfg(enable_net)]
use crate::net;
#[cfg(enable_vfs)]
use crate::vfs;
use crate::{
    allocator, arch, boards,
    devices::{
        console,
        tty::{n_tty::Tty, termios::Termios},
        DeviceManager,
    },
    logger, scheduler,
    sync::SpinLock,
    thread, time,
};
use alloc::string::String;
use blueos_driver::uart::UartConfig;
use blueos_hal::{Configuration, PlatPeri};
use core::{
    ptr::{addr_of, addr_of_mut},
    sync::atomic::{AtomicBool, Ordering},
};
use spin::Once;

// We have to put these globals in the .data section. If not specified explicitly,
// they might be put in the .bss section and might be used before they are initialized.
#[unsafe(link_section = ".data")]
pub(crate) static mut INIT_BSS_DONE: bool = false;
#[unsafe(link_section = ".data")]
pub(crate) static mut INIT_ARRAY_DONE: bool = false;
#[unsafe(link_section = ".data")]
pub(crate) static INIT_HEAP_DONE: AtomicBool = AtomicBool::new(false);
#[unsafe(link_section = ".data")]
pub(crate) static mut INIT_VFS_DONE: bool = false;

// See https://github.com/rust-lang/rust/pull/134213 for more details about naked function.
#[unsafe(no_mangle)]
#[unsafe(naked)]
pub unsafe extern "C" fn _start() {
    // Arch is responsible to init cores. After initializing
    // cores, arch_bootstrap should continue with `init`.
    crate::arch_bootstrap!(__sys_stack_start, __sys_stack_end, init);
}

unsafe extern "C" {
    pub static __init_array_start: extern "C" fn();
    pub static __init_array_end: extern "C" fn();
    // Apps' entries should be put in bk_app_array section.
    pub static __bk_app_array_start: extern "C" fn();
    pub static __bk_app_array_end: extern "C" fn();
    pub static mut __bss_start: u8;
    pub static mut __bss_end: u8;
    pub static mut __sys_stack_start: u8;
    pub static mut __sys_stack_end: u8;
    #[cfg(not(paging))]
    pub static mut __heap_start: u8;
    #[cfg(not(paging))]
    pub static mut __heap_end: u8;
    pub static mut _end: u8;
}

use crate::{
    devices::{bus::Bus, i2c_core::block_i2c::BlockI2c},
    drivers::InitDriver,
};

fn init_pin_states<P: blueos_hal::pinctrl::AlterFuncPin>(pin_states: &[&P]) {
    for pin_state in pin_states {
        pin_state.init();
    }
}

extern "C" fn init() {
    boards::init();
    #[cfg(not(paging))]
    init_heap();
    init_runtime();
    init_pin_states(crate::boards::PIN_STATES);

    let uart = crate::boards::get_device!(console_uart);
    uart.configure(&UartConfig::default()).unwrap();
    uart.enable();

    let tty0 = Tty::init(&crate::drivers::serial::TTY_SERIAL, Termios::default());
    DeviceManager::get().register_device(String::from("ttyS0"), tty0.clone());
    match console::init_console(tty0.clone()) {
        Ok(_) => {}
        Err(err) => panic!("Failed to init console: {}", crate::error::Error::from(err)),
    }

    #[cfg(virtio)]
    {
        use crate::devices::virtio;
        use flat_device_tree::Fdt;
        // Locate the device tree. Per the RISC-V boot protocol the DTB address
        // is passed in `a1`; it may be repositioned based on RAM size and must
        // not be hardcoded. Use the address captured from `a1` on all RV64
        // platforms, so every RV64 board benefits -- not just QEMU. Other
        // architectures (e.g. AArch64) keep the fixed `DRAM_BASE` convention.
        #[cfg(target_arch = "riscv64")]
        let fdt_addr = crate::arch::riscv::boot_dtb_addr();
        #[cfg(not(target_arch = "riscv64"))]
        let fdt_addr = crate::boards::DRAM_BASE as *const u8;
        // SAFETY: The FDT pointer came from the bootloader/firmware and is
        // valid for the kernel's lifetime; this is the only place we use it.
        // Some RV64 test images (e.g. loader_unittest) use an entry path that
        // does not go through `bootstrap`, so a1 is not captured there and the
        // slot stays null. Check null *before* dereferencing: `Fdt::from_ptr`
        // reads the header at the pointer to verify its magic, and depending
        // on "reading address 0 returns zeros" to fail gracefully is a
        // platform accident, not a contract. Other architectures keep the
        // original strict behavior.
        #[cfg(target_arch = "riscv64")]
        if fdt_addr.is_null() {
            log::warn!("No DTB address from a1; skipping virtio init");
        } else if let Ok(fdt) = unsafe { Fdt::from_ptr(fdt_addr) } {
            virtio::init_virtio(&fdt);
        } else {
            log::warn!("Invalid FDT from a1; skipping virtio init");
        }
        #[cfg(not(target_arch = "riscv64"))]
        {
            let fdt = unsafe { Fdt::from_ptr(fdt_addr).unwrap() };
            virtio::init_virtio(&fdt);
        }
    }
    #[cfg(spi_core)]
    crate::boards::init_spi_bus();
    #[cfg(i2c_core)]
    crate::boards::init_i2c_bus();
    #[cfg(gpio)]
    crate::boards::init_gpio();

    #[cfg(enable_vfs)]
    init_vfs();

    scheduler::init();
    logger::logger_init();
    log::info!("BlueOS kernel booted");
    time::timer::init();
    #[cfg(kernel_async)]
    asynk::init();
    #[cfg(enable_net)]
    {
        net::init();
        net::net_manager::init();
    }

    // it's an bug in fact, but at now we use a workaround let newlib do the c++ runtime initialization
    #[cfg(not(target_board = "newlib_mps3_an547"))]
    run_init_array();

    init_apps();

    // Spawn the first user-mode process once the scheduler side is ready: ELF
    // loading, user stack and trap return into user mode. Both architectures
    // that USER_MODE can be enabled on (aarch64, riscv64) have the paging +
    // user-entry path wired end to end; the ELF bytes are embedded directly
    // into the kernel image.
    //
    // `not(test)` keeps this out of `--test` harness builds. The standalone
    // `loader_integration_test` binary has its own `main` and never enters
    // `boot::init`, so no `loader_test_exec` exclusion is needed here — and
    // that cfg is not set on the `blueos` rlib anyway (cfgs are per-crate), so
    // such a gate would be a no-op.
    #[cfg(all(
        user_mode,
        not(test),
        any(target_arch = "aarch64", target_arch = "riscv64")
    ))]
    init_user_app();

    arch::start_schedule(scheduler::schedule);
    unreachable!("We should have jumped to the schedule loop!");
}

pub(crate) fn init_runtime() {
    init_bss();
}

#[cfg(enable_vfs)]
pub(crate) fn init_vfs() {
    unsafe {
        if INIT_VFS_DONE {
            return;
        }
        if let Err(err) = vfs::vfs_init() {
            panic!("{}", err);
        };
        INIT_VFS_DONE = true;
    }
}

#[inline]
fn init_bss() {
    unsafe {
        if INIT_BSS_DONE {
            return;
        }
        // FIXME: Use memset?
        let mut ptr = addr_of_mut!(__bss_start);
        while ptr != addr_of_mut!(__bss_end) {
            ptr.write(0u8);
            ptr = ptr.offset(1);
        }
        INIT_BSS_DONE = true;
    }
}

#[inline(never)]
pub(crate) fn run_init_array() {
    unsafe {
        if INIT_ARRAY_DONE {
            return;
        }
        let mut my_init = addr_of!(__init_array_start);
        while my_init < addr_of!(__init_array_end) {
            (*my_init)();
            my_init = my_init.offset(1);
        }
        INIT_ARRAY_DONE = true;
    }
}

/// The first user ELF image, embedded into the kernel image at compile time.
///
/// AArch64 boots `exec_launcher`, which `execve`s `/fat/exec_app.elf` off the
/// populated FAT image and therefore also exercises the VFS + execve path.
/// RV64 boots `exec_app` directly: its default runner attaches no block device,
/// and `exec_app` needs no filesystem at all — it ends through the
/// `ExitThread` syscall, which is the shortest observable proof that user mode
/// is live (the syscall must arrive as `ECALL_FROM_U`, cause 8).
#[cfg(all(user_mode, not(test), target_arch = "aarch64"))]
static LAUNCHER_ELF: &[u8] = include_bytes!(env!("LAUNCHER_ELF_PATH"));
#[cfg(all(user_mode, not(test), target_arch = "riscv64"))]
static LAUNCHER_ELF: &[u8] = include_bytes!(env!("EXEC_APP_ELF_PATH"));

/// argv[0] of the embedded image, matching the static above.
#[cfg(all(user_mode, not(test), target_arch = "aarch64"))]
const LAUNCHER_ARGV0: &[u8] = b"exec_launcher";
#[cfg(all(user_mode, not(test), target_arch = "riscv64"))]
const LAUNCHER_ARGV0: &[u8] = b"exec_app";

/// Spawn the first user-mode process end to end.
///
/// Builds a child process under the root, prepares its user stack, feeds the
/// embedded ELF bytes to the loader pipeline to map the image into the user
/// address space. Per path 3, the user table is activated for the duration of
/// the pipeline so `write_image`, `zero_image`, and `CodeCache::synchronize`
/// translate user VAs through hardware translation, then deactivated before the
/// thread is forged — the first context switch re-activates it and returns to
/// user mode at the entry.
///
/// Every failure is logged and skipped (no panic): a missing image or a stack
/// shortage must not abort the kernel bring-up that already started the
/// scheduler-bound kernel threads in [`init_apps`].
#[cfg(all(
    user_mode,
    not(test),
    any(target_arch = "aarch64", target_arch = "riscv64")
))]
#[inline(never)]
fn init_user_app() {
    use crate::{
        loader::adapters::{KernelCodeCache, SliceElfReader},
        mm::AddressSpaceImageAllocator,
    };
    use alloc::sync::Arc;
    use blueos_loader::{memory::TargetAddress, LoadedImage};

    let root = crate::process::ProcessManager::get().root_process();
    let proc = match crate::process::ProcessManager::get().create_process(Arc::downgrade(root)) {
        Ok(proc) => proc,
        Err(err) => {
            log::warn!("init_user_app: create_process failed: {}", err);
            return;
        }
    };
    let aspace = proc.address_space().clone();

    // Prepare the initial user stack: backing pages, then the argc/argv/envp/auxv
    // startup frame. The returned SP is the 16-byte-aligned first EL0 SP.
    let stack_size = blueos_kconfig::CONFIG_MAIN_THREAD_STACK_SIZE as usize;
    if let Err(err) = aspace.init_user_stack(stack_size) {
        log::warn!("init_user_app: init_user_stack failed: {}", err);
        return;
    }
    let start = match aspace.build_user_stack(&[LAUNCHER_ARGV0], &[], &[]) {
        Ok(start) => start,
        Err(err) => {
            log::warn!("init_user_app: build_user_stack failed: {}", err);
            return;
        }
    };
    let sp = start.sp();

    // Feed the embedded ELF bytes to the loader pipeline. The slice reader
    // issues positional reads over the in-image `.rodata` bytes — no VFS, no
    // virtio, no full-image heap buffer; the bytes flow reader → loader's
    // 512-byte scratch → user pages.
    let reader = SliceElfReader::new(LAUNCHER_ELF);

    // Path 3: activate the user table for the duration of the loader pipeline
    // so write_image/zero_image and CodeCache::synchronize translate user VAs
    // through hardware rather than software walks. boot runs before
    // start_schedule, so this activation is a non-concurrent transient — no
    // scheduler, no other cores, no threads can touch the translation root.
    arch::switch_user_address_space(None, Some(aspace.root_address()));

    let loaded: LoadedImage<_> = match blueos_loader::load_elf(
        reader,
        crate::loader::load_request(),
        AddressSpaceImageAllocator::new(aspace.clone()),
        &mut KernelCodeCache::new(),
    ) {
        Ok(loaded) => loaded,
        Err(err) => {
            // Deactivate before returning so a failed load does not leak an
            // active user table into the rest of bring-up.
            arch::switch_user_address_space(Some(aspace.root_address()), None);
            log::warn!("init_user_app: loader pipeline failed: {:?}", err);
            return;
        }
    };

    // Load done: drop back to kernel-only translation (the kernel half of the
    // table is unchanged). Entry extraction, kernel-stack allocation, and spawn
    // are all kernel-side and never touch user VAs. The scheduler re-activates
    // this table on the first context switch into the user thread.
    arch::switch_user_address_space(Some(aspace.root_address()), None);

    let entry: TargetAddress = match loaded.entry() {
        Some(entry) => entry,
        None => {
            log::warn!("init_user_app: ELF has no entry point");
            return;
        }
    };
    // exec_app is ET_EXEC, so the header entry is the PC directly.
    let pc = entry.get() as usize;

    // Kernel-side stack for the user thread's saved context.
    let kstack = match thread::Stack::from_size(stack_size) {
        Some(stack) => stack,
        None => {
            log::warn!("init_user_app: kernel stack allocation failed");
            return;
        }
    };
    // `.start()` enqueues the thread ready (GlobalQueueVisitor::add +
    // queue_ready_thread); the first schedule picks it up.
    let node = thread::Builder::user(pc, sp).set_stack(kstack).start();
    if !proc.add_thread(node) {
        log::warn!("init_user_app: user thread already linked to a process");
    }

    // Leak the loaded image: it owns the `AddressSpaceImageMapping` that backs
    // the user pages the thread now executes. `LoadedImage` has no
    // take-ownership accessor (the old `into_mapping()` was removed), so forget
    // the whole image — its `Drop` is skipped, which in turn skips the
    // mapping's `Drop` (the `release_image` in `AddressSpaceImageMapping::drop`),
    // keeping the backing alive for the life of the booted image. A clean
    // teardown path is D-trap-fault/exit work.
    core::mem::forget(loaded);
    log::info!(
        "init_user_app: spawned user process at pc={:#x} sp={:#x}",
        pc,
        sp
    );
}

#[inline(never)]
fn init_apps() {
    #[cfg(enable_process)]
    let root = crate::process::ProcessManager::get().root_process();

    unsafe {
        let mut app = addr_of!(__bk_app_array_start);
        while app < addr_of!(__bk_app_array_end) {
            let stack =
                thread::Stack::from_size(blueos_kconfig::CONFIG_MAIN_THREAD_STACK_SIZE as usize)
                    .expect("Invalid main thread stack size");
            let node = thread::Builder::new(thread::Entry::C(*app))
                .set_stack(stack)
                .build();
            #[cfg(enable_process)]
            {
                let proc = crate::process::ProcessManager::get()
                    .create_process(alloc::sync::Arc::downgrade(root))
                    .unwrap_or_else(|e| {
                        panic!("failed to create app process. app addr: {:p}: {}", app, e)
                    });
                assert!(
                    proc.add_thread(node.clone()),
                    "fresh app thread already linked"
                );
            }
            assert_eq!(scheduler::queue_ready_thread(thread::IDLE, node), Ok(()));
            app = app.offset(1);
        }
    }
}

#[inline(never)]
#[cfg(all(paging, not(allocator_buddy)))]
pub(crate) fn init_frames(regions: &[crate::mm::memory_bank::MemoryRegion]) {
    use crate::mm::paging::first_fit::FirstFitFrameAllocator;

    // SAFETY: CPU0 calls this once after runtime initialization. The static
    // array is exclusively transferred to FirstFit. The reserved regions cover
    // this array, the kernel, stacks and boot table; heap backing follows later.
    unsafe {
        FirstFitFrameAllocator::instance()
            .init(regions)
            .expect("failed to initialize FirstFit frame allocator");
    }
}

// RV64 under paging still initializes the buddy-backed heap here: the M-mode
// kernel is never translated, so there is no page_heap to publish. The board's
// staged init calls this directly instead of the generic boot path.
#[cfg(any(not(paging), target_arch = "riscv64"))]
#[inline(never)]
pub(crate) fn init_heap() {
    if INIT_HEAP_DONE.load(Ordering::Acquire) {
        return;
    }

    // Buddy builds hand it the board's physical DRAM range; the allocator
    // derives the heap window from that same range. Other builds use the
    // linker-provided heap window.
    #[cfg(allocator_buddy)]
    allocator::init_heap(
        crate::boards::PHYS_DRAM_BASE as *mut u8,
        crate::boards::PHYS_DRAM_BASE
            .checked_add(crate::boards::PHYS_DRAM_SIZE)
            .expect("physical DRAM range overflows") as *mut u8,
    );
    #[cfg(not(allocator_buddy))]
    allocator::init_heap(addr_of_mut!(__heap_start), addr_of_mut!(__heap_end));
    INIT_HEAP_DONE.store(true, Ordering::Release);
}
