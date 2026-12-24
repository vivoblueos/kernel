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

pub(crate) mod asm;
#[cfg(paging)]
pub(crate) mod cache;
pub(crate) mod cpu;
mod exception;
pub mod irq;
pub(crate) mod mmu;
#[cfg(paging)]
pub(crate) mod page;
mod page_fault;
pub(crate) mod psci;
pub(crate) mod vector;
pub(crate) mod virt;

#[cfg(paging)]
pub use cache::Aarch64CodeCache;

use crate::{
    mm::{PhysicalAddress, VirtualAddress},
    scheduler,
};
use aarch64_cpu::{
    asm::wfi,
    registers::{Readable, Writeable, DAIF, MPIDR_EL1, SP},
};
use core::{
    fmt,
    mem::offset_of,
    sync::{
        atomic,
        atomic::{AtomicU8, Ordering},
    },
};
use cpu::{cpu_affinity, cpu_id_from_mpidr};
use scheduler::ContextSwitchHookHolder;

pub(crate) const NR_SWITCH: usize = !0;

// Temporary stack used during early boot (before MMU is enabled).
#[repr(C, align(16))]
pub struct TempBootStack([u8; 4096]);
#[used]
#[cfg_attr(compatible_old_toolchain, link_section = ".temp_boot_stack")]
#[cfg_attr(
    not(compatible_old_toolchain),
    unsafe(link_section = ".temp_boot_stack")
)]
pub static mut TEMP_BOOT_STACK: [TempBootStack; blueos_kconfig::CONFIG_NUM_CORES as usize] =
    [const { TempBootStack([0u8; 4096]) }; blueos_kconfig::CONFIG_NUM_CORES as usize];

#[macro_export]
macro_rules! enter_el1 {
    () => {
        concat!(
            "
        // Keep the DTB address across the EL2 calls in a callee-saved register.
        mov x20, x0
        mrs x0, cpacr_el1
        orr x0, x0, #(0x3 << 20)
        msr cpacr_el1, x0
        isb
        // Enable CNTP to EL1 for systick.
        mrs     x0, cnthctl_el2
        orr     x0, x0, #3
        msr     cnthctl_el2, x0
        msr     cntvoff_el2, xzr
        // Enable AArch64 in EL1.
        // Calculate per-core stack offset
        // We reserve the top 4KB of each core's 16KB chunk for EL2.
        adrp x1, {stack_end}
        add x1, x1, :lo12:{stack_end}
        ",
            $crate::aarch64_read_cpu_id!(),
            "
        lsl x9, x9, #14
        sub x1, x1, x9
        mov sp, x1
        mov x19, x1
        sub x2, x1, #0x1000
        msr sp_el1, x2
        // Enable to switch into EL2.
        bl {virt_init}
        // Set EL1 sp and mask daif in EL2.
        mov x0, #0x3C5
        msr spsr_el2, x0
        // Enable EL1 MMU while still in EL2.
        adrp x4, {tmp_stack}
        add x4, x4, :lo12:{tmp_stack}
        ",
            $crate::aarch64_read_cpu_id!(),
            "
        add x9, x9, #1
        add x4, x4, x9, lsl #12
        mov sp, x4
        bl {init_el1_enable_mmu}
        mov sp, x19
        // Set EL1 entry and enter.
        ldr x12, ={kernel_virt_start}
        adrp x0, {stack_start}
        add x0, x0, :lo12:{stack_start}
        add x0, x0, x12
        adrp x1, {stack_end}
        add x1, x1, :lo12:{stack_end}
        add x1, x1, x12
        adrp x2, {cont}
        add x2, x2, :lo12:{cont}
        add x2, x2, x12
        // `adrp`+`:lo12:` instead of `adr` for distance-independence: in
        // large builds (notably the `kernel_unittest` test binary, whose
        // monomorphized generics push `_start` and `jump_to_high_va` >1MB
        // apart) the ±1MB range of `R_AARCH64_ADR_PREL_LO21` overflows.
        // `adrp` resolves to the same PC-relative physical address as `adr`
        // (the identity mapping is still live here) but tolerates ±4GB.
        adrp x3, {entry}
        add x3, x3, :lo12:{entry}
        msr elr_el2, x3
        eret
        "
        )
    };
}

#[macro_export]
macro_rules! arch_bootstrap {
    ($stack_start:path, $stack_end:path, $cont: path) => {
        core::arch::naked_asm!(
            "
            // The 64-byte arm64 Image header, described in the Linux kernel
            // Documentation/arch/arm64/booting.rst. Boot loaders such as
            // U-Boot's `booti` validate and parse this header before
            // entering the image.
            add     x13, x18, #0x16        // 0x00 code0: \"MZ\"
            b       1f                      // 0x04 code1: branch over the header
            .quad   {text_offset}           // 0x08 text_offset
            .quad   {image_end} - {image_start} // 0x10 image_size
            .quad   0x8                     // 0x18 flags: bit3, keep placement
            .quad   0                       // 0x20 reserved
            .quad   0                       // 0x28 reserved
            .quad   0                       // 0x30 reserved
            .word   0x644d5241              // 0x38 magic \"ARM\\x64\"
            .word   0                       // 0x3C res5
            1:
            ",
            $crate::enter_el1!(),
            text_offset = const $crate::boards::TEXT_OFFSET,
            image_start = sym $crate::boot::_start,
            image_end = sym $crate::boot::_end,
            entry = sym $crate::arch::aarch64::jump_to_high_va,
            virt_init = sym $crate::arch::aarch64::virt::virt_init,
            init_el1_enable_mmu = sym $crate::arch::aarch64::mmu::init_el1_enable_mmu,
            kernel_virt_start = const $crate::arch::aarch64::mmu::KERNEL_VIRT_START,
            tmp_stack = sym $crate::arch::aarch64::TEMP_BOOT_STACK,
            cpu_affinities = sym $crate::arch::aarch64::cpu::CPU_AFFINITIES,
            cpu_count = const blueos_kconfig::CONFIG_NUM_CORES,
            mpidr_mask = const $crate::arch::aarch64::cpu::MPIDR_HWID_BITMASK,
            stack_start = sym $stack_start,
            stack_end = sym $stack_end,
            cont = sym $cont,
        )
    };
}

#[macro_export]
macro_rules! aarch64_save_context_prologue {
    () => {
        "
        sub sp, sp, #{stack_size}
        str lr, [sp, #{lr}]
        "
    };
}

#[macro_export]
macro_rules! aarch64_restore_context_epilogue {
    () => {
        "
        ldr lr, [sp, #{lr}]
        add sp, sp, #{stack_size}
        "
    };
}

#[macro_export]
macro_rules! aarch64_save_context {
    () => {
        "
        stp x0, x1, [sp, #{x0}]
        stp x2, x3, [sp, #{x2}]
        stp x4, x5, [sp, #{x4}]
        stp x6, x7, [sp, #{x6}]
        stp x8, x9, [sp, #{x8}]
        stp x10, x11, [sp, #{x10}]
        stp x12, x13, [sp, #{x12}]
        stp x14, x15, [sp, #{x14}]
        stp x16, x17, [sp, #{x16}]
        stp x18, x19, [sp, #{x18}]
        stp x20, x21, [sp, #{x20}]
        stp x22, x23, [sp, #{x22}]
        stp x24, x25, [sp, #{x24}]
        stp x26, x27, [sp, #{x26}]
        stp x28, x29, [sp, #{x28}]
        mrs x8, elr_el1
        str x8, [sp, #{elr}]
        mrs x8, spsr_el1
        str x8, [sp, #{spsr}]
        mrs x8, sp_el0
        str x8, [sp, #{sp_el0}]
        stp q0, q1, [sp, #{v0}]
        stp q2, q3, [sp, #{v2}]
        stp q4, q5, [sp, #{v4}]
        stp q6, q7, [sp, #{v6}]
        stp q8, q9, [sp, #{v8}]
        stp q10, q11, [sp, #{v10}]
        stp q12, q13, [sp, #{v12}]
        stp q14, q15, [sp, #{v14}]
        stp q16, q17, [sp, #{v16}]
        stp q18, q19, [sp, #{v18}]
        stp q20, q21, [sp, #{v20}]
        stp q22, q23, [sp, #{v22}]
        stp q24, q25, [sp, #{v24}]
        stp q26, q27, [sp, #{v26}]
        stp q28, q29, [sp, #{v28}]
        stp q30, q31, [sp, #{v30}]
        mrs x8, fpcr
        str x8, [sp, #{fpcr}]
        mrs x8, fpsr
        str x8, [sp, #{fpsr}]
        "
    };
}

#[macro_export]
macro_rules! aarch64_restore_context {
    () => {
        "
        ldr x8, [sp, #{fpcr}]
        msr fpcr, x8
        ldr x8, [sp, #{fpsr}]
        msr fpsr, x8
        ldp q0, q1, [sp, #{v0}]
        ldp q2, q3, [sp, #{v2}]
        ldp q4, q5, [sp, #{v4}]
        ldp q6, q7, [sp, #{v6}]
        ldp q8, q9, [sp, #{v8}]
        ldp q10, q11, [sp, #{v10}]
        ldp q12, q13, [sp, #{v12}]
        ldp q14, q15, [sp, #{v14}]
        ldp q16, q17, [sp, #{v16}]
        ldp q18, q19, [sp, #{v18}]
        ldp q20, q21, [sp, #{v20}]
        ldp q22, q23, [sp, #{v22}]
        ldp q24, q25, [sp, #{v24}]
        ldp q26, q27, [sp, #{v26}]
        ldp q28, q29, [sp, #{v28}]
        ldp q30, q31, [sp, #{v30}]
        ldr x8, [sp, #{spsr}]
        and x9, x8, #~(1 << 7)
        msr spsr_el1, x9
        ldr x8, [sp, #{elr}]
        msr elr_el1, x8
        // Returning to EL0 (SPSR.M[3:0] == 0b0000 → bit 2 clear): install the
        // saved sp_el0 as SP_EL0 before `eret`. EL1 returns (EL1t/EL1h, bit 2
        // set) keep running on SP_EL1 and skip this write.
        tbz x9, #2, 1f
        b 2f
1:
        ldr x8, [sp, #{sp_el0}]
        msr sp_el0, x8
2:
        ldp x0, x1, [sp, #{x0}]
        ldp x2, x3, [sp, #{x2}]
        ldp x4, x5, [sp, #{x4}]
        ldp x6, x7, [sp, #{x6}]
        ldp x8, x9, [sp, #{x8}]
        ldp x10, x11, [sp, #{x10}]
        ldp x12, x13, [sp, #{x12}]
        ldp x14, x15, [sp, #{x14}]
        ldp x16, x17, [sp, #{x16}]
        ldp x18, x19, [sp, #{x18}]
        ldp x20, x21, [sp, #{x20}]
        ldp x22, x23, [sp, #{x22}]
        ldp x24, x25, [sp, #{x24}]
        ldp x26, x27, [sp, #{x26}]
        ldp x28, x29, [sp, #{x28}]
        "
    };
}

#[derive(Default, Debug)]
#[repr(C, align(16))]
pub struct Context {
    pub x0: usize,
    pub x1: usize,
    pub x2: usize,
    pub x3: usize,
    pub x4: usize,
    pub x5: usize,
    pub x6: usize,
    pub x7: usize,
    pub x8: usize,
    pub x9: usize,
    pub x10: usize,
    pub x11: usize,
    pub x12: usize,
    pub x13: usize,
    pub x14: usize,
    pub x15: usize,
    pub x16: usize,
    pub x17: usize,
    pub x18: usize,
    pub x19: usize,
    pub x20: usize,
    pub x21: usize,
    pub x22: usize,
    pub x23: usize,
    pub x24: usize,
    pub x25: usize,
    pub x26: usize,
    pub x27: usize,
    pub x28: usize,
    pub fp: usize, // x29
    pub lr: usize, // x30
    pub elr: usize,
    pub spsr: usize,
    pub sp_el0: usize,
    pub v0: [u64; 2],
    pub v1: [u64; 2],
    pub v2: [u64; 2],
    pub v3: [u64; 2],
    pub v4: [u64; 2],
    pub v5: [u64; 2],
    pub v6: [u64; 2],
    pub v7: [u64; 2],
    pub v8: [u64; 2],
    pub v9: [u64; 2],
    pub v10: [u64; 2],
    pub v11: [u64; 2],
    pub v12: [u64; 2],
    pub v13: [u64; 2],
    pub v14: [u64; 2],
    pub v15: [u64; 2],
    pub v16: [u64; 2],
    pub v17: [u64; 2],
    pub v18: [u64; 2],
    pub v19: [u64; 2],
    pub v20: [u64; 2],
    pub v21: [u64; 2],
    pub v22: [u64; 2],
    pub v23: [u64; 2],
    pub v24: [u64; 2],
    pub v25: [u64; 2],
    pub v26: [u64; 2],
    pub v27: [u64; 2],
    pub v28: [u64; 2],
    pub v29: [u64; 2],
    pub v30: [u64; 2],
    pub v31: [u64; 2],
    pub fpcr: u64,
    pub fpsr: u64,
}

impl Context {
    #[inline]
    pub(crate) fn init(&mut self) -> &mut Self {
        self.spsr = 0b0101;
        self
    }

    /// Forge the first-entry context for a user thread.
    ///
    /// `spsr = 0b0000` selects EL0t with IRQ unmasked, so the shared
    /// trap-return path (`aarch64_restore_context!` + `eret`) drops to EL0 at
    /// `pc` with `sp_el0` installed as SP_EL0. Kernel threads keep using
    /// [`Context::init`] (EL1h, SP_EL1); their `sp_el0` stays 0 and is never
    /// written back, since the restore path only loads SP_EL0 for EL0 returns.
    #[inline]
    pub(crate) fn init_user(&mut self, pc: usize, sp: usize) -> &mut Self {
        self.spsr = 0b0000;
        self.elr = pc;
        self.sp_el0 = sp;
        self
    }

    // We are following C-ABI, since Rust ABI is not stabilized.
    // FIXME: rustc miscompiles it if inlined.
    #[inline(never)]
    pub(crate) fn set_return_address(&mut self, lr: usize) -> &mut Self {
        self.elr = lr;
        self
    }

    #[inline]
    pub(crate) fn set_arg(&mut self, index: usize, val: usize) -> &mut Self {
        match index {
            0 => self.x0 = val,
            1 => self.x1 = val,
            2 => self.x2 = val,
            3 => self.x3 = val,
            4 => self.x4 = val,
            5 => self.x5 = val,
            6 => self.x6 = val,
            7 => self.x7 = val,
            _ => {}
        }
        self
    }

    pub(crate) fn set_return_value(&mut self, val: usize) -> &mut Self {
        self.x0 = val;
        self
    }

    /// Replace the active syscall-return frame with a fresh user image.
    pub(crate) fn replace_current_user_image(&mut self, entry: usize, stack: usize) {
        self.init_user(entry, stack);
        self.x0 = 0;
        self.x1 = 0;
        self.x2 = 0;
        self.x3 = 0;
        self.x4 = 0;
        self.x5 = 0;
        self.x6 = 0;
        self.x7 = 0;
        self.x8 = 0;
        self.x9 = 0;
        self.x10 = 0;
        self.x11 = 0;
        self.x12 = 0;
        self.x13 = 0;
        self.x14 = 0;
        self.x15 = 0;
        self.x16 = 0;
        self.x17 = 0;
        self.x18 = 0;
        self.x19 = 0;
        self.x20 = 0;
        self.x21 = 0;
        self.x22 = 0;
        self.x23 = 0;
        self.x24 = 0;
        self.x25 = 0;
        self.x26 = 0;
        self.x27 = 0;
        self.x28 = 0;
        self.fp = 0;
        self.lr = entry;
    }

    /// Locate the live EL0 syscall-return frame on the current user thread's
    /// kernel stack.
    pub(crate) fn current_el0_svc_frame() -> *mut Context {
        let current = crate::scheduler::current_thread();
        let top = current.stack_base() + current.stack_size();
        let align = core::mem::align_of::<Context>();
        let size = core::mem::size_of::<Context>();
        let base = top - (size + align);
        let padding = (align - base % align) % align;
        (base + padding) as *mut Context
    }
}

impl fmt::Display for Context {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "Context {{")?;
        write!(f, "x0: {:?}", self.x0)?;
        write!(f, "x1: {:?}", self.x1)?;
        write!(f, "x2: {:?}", self.x2)?;
        write!(f, "x3: {:?}", self.x3)?;
        write!(f, "x4: {:?}", self.x4)?;
        write!(f, "x5: {:?}", self.x5)?;
        write!(f, "x6: {:?}", self.x6)?;
        write!(f, "x7: {:?}", self.x7)?;
        write!(f, "x8: {:?}", self.x8)?;
        write!(f, "x9: {:?}", self.x9)?;
        write!(f, "x10: {:?}", self.x10)?;
        write!(f, "x11: {:?}", self.x11)?;
        write!(f, "x12: {:?}", self.x12)?;
        write!(f, "x13: {:?}", self.x13)?;
        write!(f, "x14: {:?}", self.x14)?;
        write!(f, "x15: {:?}", self.x15)?;
        write!(f, "x16: {:?}", self.x16)?;
        write!(f, "x17: {:?}", self.x17)?;
        write!(f, "x18: {:?}", self.x18)?;
        write!(f, "x19: {:?}", self.x19)?;
        write!(f, "x20: {:?}", self.x20)?;
        write!(f, "x21: {:?}", self.x21)?;
        write!(f, "x22: {:?}", self.x22)?;
        write!(f, "x23: {:?}", self.x23)?;
        write!(f, "x24: {:?}", self.x24)?;
        write!(f, "x25: {:?}", self.x25)?;
        write!(f, "x26: {:?}", self.x26)?;
        write!(f, "x27: {:?}", self.x27)?;
        write!(f, "x28: {:?}", self.x28)?;
        write!(f, "fp: {:?}", self.fp)?;
        write!(f, "lr: {:?}", self.lr)?;
        write!(f, "elr: {:?}", self.elr)?;
        write!(f, "spsr: {:?}", self.spsr)?;
        write!(f, "v0: {:?}", self.v0)?;
        write!(f, "v1: {:?}", self.v1)?;
        write!(f, "v2: {:?}", self.v2)?;
        write!(f, "v3: {:?}", self.v3)?;
        write!(f, "v4: {:?}", self.v4)?;
        write!(f, "v5: {:?}", self.v5)?;
        write!(f, "v6: {:?}", self.v6)?;
        write!(f, "v7: {:?}", self.v7)?;
        write!(f, "v8: {:?}", self.v8)?;
        write!(f, "v9: {:?}", self.v9)?;
        write!(f, "v10: {:?}", self.v10)?;
        write!(f, "v11: {:?}", self.v11)?;
        write!(f, "v12: {:?}", self.v12)?;
        write!(f, "v13: {:?}", self.v13)?;
        write!(f, "v14: {:?}", self.v14)?;
        write!(f, "v15: {:?}", self.v15)?;
        write!(f, "v16: {:?}", self.v16)?;
        write!(f, "v17: {:?}", self.v17)?;
        write!(f, "v18: {:?}", self.v18)?;
        write!(f, "v19: {:?}", self.v19)?;
        write!(f, "v20: {:?}", self.v20)?;
        write!(f, "v21: {:?}", self.v21)?;
        write!(f, "v22: {:?}", self.v22)?;
        write!(f, "v23: {:?}", self.v23)?;
        write!(f, "v24: {:?}", self.v24)?;
        write!(f, "v25: {:?}", self.v25)?;
        write!(f, "v26: {:?}", self.v26)?;
        write!(f, "v27: {:?}", self.v27)?;
        write!(f, "v28: {:?}", self.v28)?;
        write!(f, "v29: {:?}", self.v29)?;
        write!(f, "v30: {:?}", self.v30)?;
        write!(f, "v31: {:?}", self.v31)?;
        write!(f, "fpcr: {:?}", self.fpcr)?;
        write!(f, "fpsr: {:?}", self.fpsr)?;
        write!(f, "}}")
    }
}

// FIXME: Use counter to record ISR level.
pub(crate) extern "C" fn is_in_interrupt() -> bool {
    false
}

#[inline(always)]
#[allow(clippy::empty_loop)]
pub(crate) extern "C" fn restore_context_with_hook(hook: *mut ContextSwitchHookHolder) -> ! {
    switch_context_with_hook(hook);
    loop {}
}

#[inline(never)]
pub(crate) extern "C" fn svc_switch_context_with_hook(hook: *mut ContextSwitchHookHolder) {
    unsafe {
        core::arch::asm!(
            "svc #0",
            in("x0") hook as usize,
            in("x8") NR_SWITCH,
            options(nostack),
        )
    }
}

#[inline]
pub(crate) extern "C" fn switch_context_with_hook(hook: *mut ContextSwitchHookHolder) {
    svc_switch_context_with_hook(hook)
}
#[unsafe(naked)]
pub(crate) extern "C" fn jump_to_high_va() -> ! {
    unsafe {
        core::arch::naked_asm!(
            "
                ldr x16, ={init}
                br x16
            ",
            init = sym crate::arch::aarch64::init,
        )
    }
}
#[unsafe(naked)]
pub(crate) extern "C" fn init() -> ! {
    unsafe {
        core::arch::naked_asm!(
            crate::aarch64_read_cpu_id!(),
            "
                // set sp
                lsl x8, x9, #14
                sub sp, x1, x8
                // Code, stack and runtime MMIO now use the TTBR1 high mapping.
                // Drop the TTBR0 boot identity mapping on every platform.
                msr ttbr0_el1, xzr
                dsb ish
                isb
                tlbi vmalle1
                dsb ish
                isb
                // Pass the original x0 to boot::init.
                mov x0, x20
                br x2
                ",
            cpu_affinities = sym cpu::CPU_AFFINITIES,
            cpu_count = const blueos_kconfig::CONFIG_NUM_CORES,
            mpidr_mask = const cpu::MPIDR_HWID_BITMASK,
        )
    }
}
#[unsafe(no_mangle)]
pub(crate) extern "C" fn start_schedule(cont: extern "C" fn() -> !) {
    let current = crate::scheduler::current_thread_ref();
    current.reset_saved_sp();
    let sp = current.saved_sp();
    unsafe {
        core::arch::asm!(
            "mov lr, #0",
            "mov sp, {sp}",
            "br {cont}",
            sp = in(reg) sp,
            cont = in(reg) cont,
            options(noreturn),
        )
    }
}

#[inline]
pub extern "C" fn disable_local_irq() {
    unsafe { core::arch::asm!("msr daifset, #3", options(nostack, nomem)) }
}

// Disable IRQs for the RUNNING -> RETIRED transition in `retire_me`, closing
// the window between release_pending_blocker/release_all_mutexes and the
// context switch so no IRQ can re-enter the scheduler on this dying stack. On
// AArch64 (DAIF masking) this is the same mask as `disable_local_irq`.
#[inline(always)]
pub extern "C" fn disable_irq_when_retiring() {
    disable_local_irq();
}

#[inline]
/// # Safety
/// No live execution lease may require IRQs to remain masked. Only architecture
/// entry/exit code may bypass the nesting-aware IRQ guard.
pub unsafe extern "C" fn enable_local_irq() {
    unsafe { core::arch::asm!("msr daifclr, #3", options(nostack, nomem)) }
}

#[inline]
pub extern "C" fn current_cpu_id() -> usize {
    cpu_id_from_mpidr(MPIDR_EL1.get() as usize).expect("CPU affinity missing from board topology")
}

/// Switch this CPU's user address space from the outgoing thread's root to the
/// incoming thread's root.
///
/// Cross-arch entry point: the scheduler calls `arch::switch_user_address_space`
/// uniformly, and each architecture's top-level module provides this function
/// via the `pub use <arch>::*` re-export in `arch/mod.rs`. On aarch64 this
/// delegates to [`mmu::switch_user_address_space`], which owns the TTBR0/TCR/TLB
/// sequence. `prev`/`next` are the outgoing/incoming thread's roots (`None` for
/// a kernel/idle thread). This function holds no per-CPU cache — the scheduler
/// derives both roots from the threads themselves.
#[inline]
pub(crate) fn switch_user_address_space(
    prev: Option<PhysicalAddress>,
    next: Option<PhysicalAddress>,
) {
    #[cfg(paging)]
    {
        mmu::switch_user_address_space(prev, next);
    }
    // Without paging there are no user address spaces, so both args are always
    // `None` and there is nothing to switch. The function exists for ABI
    // uniformity so the scheduler needs no `#[cfg]`.
    #[cfg(not(paging))]
    {
        let _ = (prev, next);
    }
}

#[inline(always)]
pub(crate) extern "C" fn idle() {
    wfi();
}

#[inline]
pub extern "C" fn current_sp() -> usize {
    SP.get() as usize
}

#[inline]
pub extern "C" fn disable_local_irq_save() -> usize {
    let old = DAIF.get() as usize;
    disable_local_irq();
    atomic::compiler_fence(Ordering::SeqCst);
    old
}

#[inline]
/// # Safety
/// Restore only a matching mask saved on this CPU, respecting live IRQ guards.
pub unsafe extern "C" fn enable_local_irq_restore(old: usize) {
    atomic::compiler_fence(Ordering::SeqCst);
    DAIF.set(old as u64);
}

#[inline]
pub extern "C" fn local_irq_enabled() -> bool {
    DAIF.read(DAIF::I) == 0
}

#[inline]
pub extern "C" fn pend_switch_context() {}

pub fn secondary_cpu_setup(psci_base: u32) {
    atomic::fence(Ordering::SeqCst);
    let secondary_entry = mmu::kernel_virt_to_phys(VirtualAddress::new(
        crate::boot::_start as *const () as usize,
    ))
    .into_raw();
    for i in 1..blueos_kconfig::CONFIG_NUM_CORES {
        let affinity = cpu_affinity(i as usize);
        let result = psci::cpu_on(psci_base, affinity, secondary_entry, 0);
        if result != 0 {
            crate::kearly_println!("[SMP] CPU{}: PSCI CPU_ON failed: {}", i, result);
            panic!("PSCI CPU_ON failed");
        }
    }
}
#[unsafe(naked)]
pub(crate) extern "C" fn switch_stack(
    to_sp: usize,
    cont: extern "C" fn(sp: usize, old_sp: usize),
) -> ! {
    unsafe {
        core::arch::naked_asm!(
            "
            mov x19, x1
            mov x1, sp
            mov sp, x0
            br x19
            "
        )
    }
}

pub(crate) extern "C" fn send_ipi(target_core_id: usize) {
    irq::send_sgi_to_cpu(irq::IrqNumber::new(1), target_core_id);
}
