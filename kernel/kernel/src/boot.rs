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

#[cfg(all(target_arch = "aarch64", paging, fdt))]
mod fdt;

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

#[cfg(target_arch = "aarch64")]
static BOOT_DTB: Once<crate::mm::PhysicalAddress> = Once::new();

/// The boot CPU's DTB physical address, if supplied. The blob itself is
/// neither validated nor reserved by saving its address.
#[cfg(target_arch = "aarch64")]
pub(crate) fn boot_dtb() -> Option<crate::mm::PhysicalAddress> {
    BOOT_DTB.get().copied()
}

extern "C" fn init(#[cfg(target_arch = "aarch64")] dtb_paddr: usize) {
    #[cfg(target_arch = "aarch64")]
    {
        crate::sync::local_context::init_el1_cpu_state();
        // Only the boot CPU runs stage 0. PSCI secondaries pass a context ID in x0.
        boards::init(move || {
            init_runtime();
            if dtb_paddr != 0 {
                BOOT_DTB.call_once(|| crate::mm::PhysicalAddress::new(dtb_paddr));
            }
        });
    }
    #[cfg(not(target_arch = "aarch64"))]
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
        // QEMU's ELF loader leaves x0 unset and places its DTB at DRAM_BASE.
        #[cfg(all(target_arch = "aarch64", paging, fdt))]
        let supplied = fdt::get().map(|info| info.fdt);
        #[cfg(not(all(target_arch = "aarch64", paging, fdt)))]
        let supplied: Option<Fdt> = None;
        let fdt = supplied.unwrap_or_else(|| {
            // SAFETY: The board reserves the QEMU DTB below the kernel image.
            unsafe { Fdt::from_ptr(crate::boards::DRAM_BASE as *const u8).unwrap() }
        });
        // initialize virtio
        virtio::init_virtio(&fdt);
    }
    #[cfg(spi_core)]
    crate::boards::init_spi_bus();
    #[cfg(i2c_core)]
    crate::boards::init_i2c_bus();
    #[cfg(gpio)]
    crate::boards::init_gpio();

    #[cfg(ramdisk)]
    {
        let image = fdt::get().and_then(|info| info.initrd.as_ref()).expect(
            "ram0 requires a boot DTB with /chosen/linux,initrd-start and linux,initrd-end",
        );
        let base = crate::mm::kernel_phys_to_virt(crate::mm::PhysicalAddress::new(image.start));
        // SAFETY: Only the primary reaches this point. The validated initrd
        // occupies reserved, writable, direct-mapped pages. Transfer its exact
        // byte range exclusively to the block driver for the rest of boot.
        let bytes =
            unsafe { core::slice::from_raw_parts_mut(base.into_raw() as *mut u8, image.len()) };
        crate::devices::block::ramdisk::register(bytes).expect("failed to register ram0");
    }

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
    // loading, user stack and EL0 entry. Only the aarch64 virt board has the
    // paging + user-entry path wired end to end; the ELF bytes are embedded
    // directly into the kernel image.
    //
    // `not(test)` keeps this out of `--test` harness builds. The standalone
    // `loader_integration_test` binary has its own `main` and never enters
    // `boot::init`, so no `loader_test_exec` exclusion is needed here — and
    // that cfg is not set on the `blueos` rlib anyway (cfgs are per-crate), so
    // such a gate would be a no-op.
    #[cfg(all(user_mode, target_board = "qemu_virt64_aarch64", not(test)))]
    crate::process::init::init_user_app();

    arch::start_schedule(scheduler::schedule);
    unreachable!("We should have jumped to the schedule loop!");
}

#[cfg(paging)]
pub(crate) fn memory_regions() -> crate::mm::memory_bank::MemoryRegions {
    use crate::mm::memory_bank::create_memory_region_from_memory_bank;
    #[cfg(all(target_arch = "aarch64", paging, fdt))]
    if let Some(info) = fdt::get() {
        let mut regions = create_memory_region_from_memory_bank(&info.banks);
        for payload in info.boot_regions() {
            regions.push(payload).expect("too many boot regions");
        }
        regions.sort_unstable_by_key(|r| r.base.into_raw());
        return regions;
    }
    create_memory_region_from_memory_bank(boards::MEMORY_BANKS)
}

/// Stage 1 runs once on the boot CPU, after the DTB address is available.
#[cfg(all(target_arch = "aarch64", paging))]
pub(crate) fn init_paged_memory() {
    let regions = memory_regions();
    init_frames(&regions);
    crate::mm::kernel_space::init_kernel_space(&regions)
        .expect("failed to initialize kernel address space");
    crate::allocator::init_paged_heap().expect("failed to initialize page heap");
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

#[cfg(not(paging))]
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
