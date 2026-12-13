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

pub(crate) mod irq;
// Sv39 page tables need 64-bit registers. The 32-bit RISC-V boards compile
// this module too, so the paging half is gated on the target architecture
// rather than a Kconfig option. `mmu.rs` itself depends only on `core` and is
// therefore also includable in host unit tests.
#[cfg(target_arch = "riscv64")]
pub(crate) mod mmu;
// PMP opens the low 4 GiB to U-mode. The function body is itself gated on
// target_pointer_width = 64, so this declaration is safe on every board.
mod pmp;
mod trap;

use crate::{
    boards, irq as sysirq, mm::PhysicalAddress, scheduler, scheduler::ContextSwitchHookHolder,
    support::DisableInterruptGuard,
};
use core::{
    cell::Cell,
    intrinsics::unlikely,
    mem::offset_of,
    sync::atomic::{compiler_fence, AtomicUsize, Ordering},
};
pub use trap::*;

pub(crate) const NR_SWITCH: usize = !0;
const NUM_CORES: usize = blueos_kconfig::CONFIG_NUM_CORES as usize;
// See https://five-embeddev.com/riscv-priv-isa-manual/Priv-v1.12/machine.html#machine-status-registers-mstatus-and-mstatush
pub(crate) const MSTATUS_MIE: usize = 1 << 3;
pub(crate) const MSTATUS_MPIE: usize = 1 << 7;
pub(crate) const MSTATUS_MPP_MASK: usize = 0b11 << 11;
pub(crate) const MSTATUS_MPP_U: usize = 0b00 << 11;
pub(crate) const MSTATUS_MPP_S: usize = 0b01 << 11;
pub(crate) const MSTATUS_MPP_M: usize = 0b11 << 11;
/// `mstatus` for the first `mret` into U-mode.
///
/// `MPP = U` is what actually drops the privilege level — `mret` returns to the
/// mode named there, and it defaults to M-mode after `bootstrap` set it. `MPIE`
/// is set because `mret` reloads `MIE` from it; without it the new process could
/// never be preempted by the timer.
pub(crate) const USER_MSTATUS: usize = MSTATUS_MPP_U | MSTATUS_MPIE;
// A typo here would silently put the "user" program back in M-mode, where the
// page table is ignored and every CSR is writable, so check it at compile time.
const _: () = assert!(USER_MSTATUS & MSTATUS_MPP_MASK == MSTATUS_MPP_U);
pub(crate) const MIE_SSIE: usize = 1 << 1;
pub(crate) const MIE_MSIE: usize = 1 << 3;
pub(crate) const MIE_STIE: usize = 1 << 5;
pub(crate) const MIE_MTIE: usize = 1 << 7;
pub(crate) const MIE_SEIE: usize = 1 << 9;
pub(crate) const MIE_MEIE: usize = 1 << 11;

// FIXME: We don't need atomic here.
static mut PENDING_SWITCH_CONTEXT: [Cell<bool>; NUM_CORES] =
    [const { Cell::new(false) }; NUM_CORES];

/// The `Context` this hart built in `trap_entry`, one slot per hart.
///
/// `execve` has to repoint the *live* frame from deep inside the syscall
/// handler, and deriving its address from the thread's stack bounds only works
/// while the thread builder happens to leave exactly one alignment unit of
/// slack above it — one extra field in `Context` and the arithmetic is silently
/// off, which shows up as `execve` writing over the handler's own stack.
/// Recording the pointer where it is actually created cannot drift.
static CURRENT_TRAP_FRAME: [AtomicUsize; NUM_CORES] = [const { AtomicUsize::new(0) }; NUM_CORES];

/// Publish the frame `trap_entry` just built on this hart.
#[inline]
pub(crate) fn set_current_trap_frame(frame: usize) {
    CURRENT_TRAP_FRAME[current_cpu_id()].store(frame, Ordering::Relaxed);
}

/// The frame `trap_entry` built on this hart, or null outside a trap.
#[inline]
pub(crate) fn current_trap_frame() -> *mut Context {
    CURRENT_TRAP_FRAME[current_cpu_id()].load(Ordering::Relaxed) as *mut Context
}

#[inline]
pub(crate) extern "C" fn pend_switch_context() {
    if !sysirq::is_in_irq() {
        scheduler::relinquish_me();
        return;
    }
    let level = disable_local_irq_save();
    let id = current_cpu_id();
    unsafe { PENDING_SWITCH_CONTEXT[id].set(true) };
    unsafe { enable_local_irq_restore(level) };
}

#[inline]
pub(crate) extern "C" fn claim_switch_context() -> bool {
    let level = disable_local_irq_save();
    let id = current_cpu_id();
    let ok = unsafe { PENDING_SWITCH_CONTEXT[id].get() };
    unsafe { PENDING_SWITCH_CONTEXT[id].set(false) };
    unsafe { enable_local_irq_restore(level) };
    ok
}

#[inline]
pub(crate) extern "C" fn local_irq_enabled() -> bool {
    let x: usize;
    unsafe {
        core::arch::asm!("csrr {}, mstatus", out(reg) x,
                         options(nostack))
    };
    x & MSTATUS_MIE != 0
}

// Per-hart system stack size; arch_bootstrap! multiplies it by mhartid.
// BlueOS rustc 1.96.0-dev (894b8c318 2026-10-14) still rejects this mul in
// the full kernel's module-level assembly without .option arch, +zmmul.
// Keep the scoped assembler option and the M-extension check below.
pub const BOOT_STACK_SIZE: usize = 0x1000;

// arch_bootstrap! emits a real mul, so a target
// without the M extension must fail the build instead of trapping at boot.
#[cfg(not(target_feature = "m"))]
compile_error!("arch_bootstrap! uses mul; this target lacks the M extension");

#[macro_export]
macro_rules! arch_bootstrap {
    ($stack_start:path, $stack_end:path, $cont: path) => {
        core::arch::naked_asm!(
            "csrci mstatus, 0x8",
            "la gp, __global_pointer$",
            "la sp, {stack_end}",
            "csrr t0, mhartid",
            ".option push",
            ".option arch, +zmmul",
            "li t1, {stack_size}",
            "mul t0, t0, t1",
            ".option pop",
            "sub sp, sp, t0",
            "call {bootstrap}",
            "la t0, {cont}",
            "jalr x0, t0, 0",
            stack_size = const $crate::arch::riscv::BOOT_STACK_SIZE,
            stack_end = sym $stack_end,
            bootstrap = sym $crate::arch::riscv::bootstrap,
            cont = sym $cont,
        );
    }
}

#[cfg(target_pointer_width = "64")]
#[macro_export]
macro_rules! rv_save_context_prologue {
    () => {
        "
        addi sp, sp, -{stack_size}
        sd ra, {ra}(sp)
        "
    };
}

#[cfg(target_pointer_width = "32")]
#[macro_export]
macro_rules! rv_save_context_prologue {
    () => {
        "
        addi sp, sp, -{stack_size}
        sw ra, {ra}(sp)
        "
    };
}

#[cfg(target_pointer_width = "64")]
#[macro_export]
macro_rules! rv_restore_context_epilogue {
    () => {
        "
        ld ra, {ra}(sp)
        addi sp, sp, {stack_size}
        "
    };
}

#[cfg(target_pointer_width = "32")]
#[macro_export]
macro_rules! rv_restore_context_epilogue {
    () => {
        "
        lw ra, {ra}(sp)
        addi sp, sp, {stack_size}
        "
    };
}

/// Trap entry: land on the kernel stack when the trap came from U-mode.
///
/// RISC-V has no hardware stack switch, and `sp` still points at the user stack
/// when the trap lands. The kernel publishes the current thread's kernel stack
/// top in `mscratch` while user code runs, and zero while it runs itself, so a
/// single `csrrw` swaps the two — and the value it loads into `sp` decides
/// whether to keep the swap. Branching on `sp` costs nothing: between the two
/// swaps `sp` is never dereferenced.
///
/// Empty on 32-bit targets, which have no user mode and no `mscratch` protocol;
/// their trap sequence stays byte-for-byte unchanged.
#[cfg(target_pointer_width = "64")]
#[macro_export]
macro_rules! rv_user_entry_swap {
    () => {
        "
        csrrw sp, mscratch, sp
        beqz sp, 90f
        j 91f
        90:
        csrrw sp, mscratch, sp
        91:
        "
    };
}

#[cfg(target_pointer_width = "32")]
#[macro_export]
macro_rules! rv_user_entry_swap {
    () => {
        ""
    };
}

/// Trap return: put the user stack back in `sp` and the kernel stack back in
/// `mscratch`.
///
/// Runs after the context was popped and `mscratch` was refilled from the
/// frame, so the same swap that undid the entry re-arms the next trap. `mret`
/// only changes privilege and jumps, so `sp` must already be the user stack
/// here and no register is left to stage it.
#[cfg(target_pointer_width = "64")]
#[macro_export]
macro_rules! rv_user_exit_swap {
    () => {
        "
        csrrw sp, mscratch, sp
        beqz sp, 92f
        j 93f
        92:
        csrrw sp, mscratch, sp
        93:
        "
    };
}

#[cfg(target_pointer_width = "32")]
#[macro_export]
macro_rules! rv_user_exit_swap {
    () => {
        ""
    };
}

macro_rules! clear_mstatus_mie {
    () => {
        "
        csrci mstatus, 0x8
        "
    };
}

macro_rules! set_mstatus_mie {
    () => {
        "
        csrsi mstatus, 0x8
        "
    };
}

#[cfg(target_pointer_width = "64")]
#[macro_export]
macro_rules! rv_restore_context {
    () => {
        "
        ld t0, {mstatus}(sp)
        csrw mstatus, t0
        ld t0, {mscratch}(sp)
        csrw mscratch, t0
        ld t0, {mepc}(sp)
        csrw  mepc, t0
        ld gp, {gp}(sp)
        ld tp, {tp}(sp)
        ld t0, {t0}(sp)
        ld t1, {t1}(sp)
        ld t2, {t2}(sp)
        ld t3, {t3}(sp)
        ld t4, {t4}(sp)
        ld t5, {t5}(sp)
        ld t6, {t6}(sp)
        ld a0, {a0}(sp)
        ld a1, {a1}(sp)
        ld a2, {a2}(sp)
        ld a3, {a3}(sp)
        ld a4, {a4}(sp)
        ld a5, {a5}(sp)
        ld a6, {a6}(sp)
        ld a7, {a7}(sp)
        ld fp, {fp}(sp)
        ld s1, {s1}(sp)
        ld s2, {s2}(sp)
        ld s3, {s3}(sp)
        ld s4, {s4}(sp)
        ld s5, {s5}(sp)
        ld s6, {s6}(sp)
        ld s7, {s7}(sp)
        ld s8, {s8}(sp)
        ld s9, {s9}(sp)
        ld s10, {s10}(sp)
        ld s11, {s11}(sp)
        "
    };
}

#[cfg(target_pointer_width = "32")]
#[macro_export]
macro_rules! rv_restore_context {
    () => {
        "
        lw t0, {mstatus}(sp)
        csrw mstatus, t0
        lw t0, {mscratch}(sp)
        csrw mscratch, t0
        lw t0, {mepc}(sp)
        csrw  mepc, t0
        lw gp, {gp}(sp)
        lw tp, {tp}(sp)
        lw t0, {t0}(sp)
        lw t1, {t1}(sp)
        lw t2, {t2}(sp)
        lw t3, {t3}(sp)
        lw t4, {t4}(sp)
        lw t5, {t5}(sp)
        lw t6, {t6}(sp)
        lw a0, {a0}(sp)
        lw a1, {a1}(sp)
        lw a2, {a2}(sp)
        lw a3, {a3}(sp)
        lw a4, {a4}(sp)
        lw a5, {a5}(sp)
        lw a6, {a6}(sp)
        lw a7, {a7}(sp)
        lw fp, {fp}(sp)
        lw s1, {s1}(sp)
        lw s2, {s2}(sp)
        lw s3, {s3}(sp)
        lw s4, {s4}(sp)
        lw s5, {s5}(sp)
        lw s6, {s6}(sp)
        lw s7, {s7}(sp)
        lw s8, {s8}(sp)
        lw s9, {s9}(sp)
        lw s10, {s10}(sp)
        lw s11, {s11}(sp)
        "
    };
}

#[cfg(target_pointer_width = "64")]
#[macro_export]
macro_rules! rv_save_context {
    () => {
        "
        sd gp, {gp}(sp)
        sd tp, {tp}(sp)
        sd t0, {t0}(sp)
        sd t1, {t1}(sp)
        sd t2, {t2}(sp)
        sd t3, {t3}(sp)
        sd t4, {t4}(sp)
        sd t5, {t5}(sp)
        sd t6, {t6}(sp)
        sd a0, {a0}(sp)
        sd a1, {a1}(sp)
        sd a2, {a2}(sp)
        sd a3, {a3}(sp)
        sd a4, {a4}(sp)
        sd a5, {a5}(sp)
        sd a6, {a6}(sp)
        sd a7, {a7}(sp)
        sd fp, {fp}(sp)
        sd s1, {s1}(sp)
        sd s2, {s2}(sp)
        sd s3, {s3}(sp)
        sd s4, {s4}(sp)
        sd s5, {s5}(sp)
        sd s6, {s6}(sp)
        sd s7, {s7}(sp)
        sd s8, {s8}(sp)
        sd s9, {s9}(sp)
        sd s10, {s10}(sp)
        sd s11, {s11}(sp)
        csrr t0, mepc
        sd t0, {mepc}(sp)
        csrr t0, mscratch
        sd t0, {mscratch}(sp)
        csrr t0, mstatus
        sd t0, {mstatus}(sp)
        // Clear `mscratch` once the user `sp` is safely in the frame: a
        // *synchronous* trap raised while handling this one (bad kernel
        // pointer, misaligned access) would otherwise still see the non-zero
        // value, mistake itself for a U-mode trap and switch onto the user
        // stack — writing the saved kernel context into user-writable memory.
        csrw mscratch, zero
        "
    };
}

#[cfg(target_pointer_width = "32")]
#[macro_export]
macro_rules! rv_save_context {
    () => {
        "
        sw gp, {gp}(sp)
        sw tp, {tp}(sp)
        sw t0, {t0}(sp)
        sw t1, {t1}(sp)
        sw t2, {t2}(sp)
        sw t3, {t3}(sp)
        sw t4, {t4}(sp)
        sw t5, {t5}(sp)
        sw t6, {t6}(sp)
        sw a0, {a0}(sp)
        sw a1, {a1}(sp)
        sw a2, {a2}(sp)
        sw a3, {a3}(sp)
        sw a4, {a4}(sp)
        sw a5, {a5}(sp)
        sw a6, {a6}(sp)
        sw a7, {a7}(sp)
        sw fp, {fp}(sp)
        sw s1, {s1}(sp)
        sw s2, {s2}(sp)
        sw s3, {s3}(sp)
        sw s4, {s4}(sp)
        sw s5, {s5}(sp)
        sw s6, {s6}(sp)
        sw s7, {s7}(sp)
        sw s8, {s8}(sp)
        sw s9, {s9}(sp)
        sw s10, {s10}(sp)
        sw s11, {s11}(sp)
        csrr t0, mepc
        sw t0, {mepc}(sp)
        csrr t0, mscratch
        sw t0, {mscratch}(sp)
        csrr t0, mstatus
        sw t0, {mstatus}(sp)
        csrw mscratch, zero
        "
    };
}

#[inline]
pub(crate) extern "C" fn disable_local_irq() {
    compiler_fence(Ordering::SeqCst);
    unsafe { core::arch::asm!(clear_mstatus_mie!(), options(nostack)) };
}

// `retire_me` calls this to bracket the RUNNING -> RETIRED transition, but on
// RISC-V it is a no-op: closing the IRQ window across a switch is only correct
// here when disable/enable are paired at the same call site (e.g.
// suspend_me_until() disables before the switch and re-enables after it
// returns). retire_me() cannot form such a pair, so the residual re-switch
// race during the RUNNING->RETIRED transition is instead blocked by the
// `preempt_count() != 0` early-return in might_switch_context()
// (arch/riscv/trap.rs) — kernel-b2 relies on disable_preempt for this window.
#[inline]
pub extern "C" fn disable_irq_when_retiring() {}

#[inline]
/// # Safety
/// No live execution lease may require IRQs to remain masked. Only architecture
/// entry/exit code may bypass the nesting-aware IRQ guard.
pub(crate) unsafe extern "C" fn enable_local_irq() {
    unsafe { core::arch::asm!(set_mstatus_mie!(), options(nostack)) };
    compiler_fence(Ordering::SeqCst);
}

#[inline]
pub(crate) extern "C" fn idle() {
    // Recheck for threads made runnable during the switch to idle.
    // Keep IRQs masked through WFI so an IRQ arriving after the check stays
    // pending. An individually enabled IRQ can wake WFI with MIE clear.
    let _irq = DisableInterruptGuard::new();
    if unlikely(scheduler::highest_ready_priority().is_some()) {
        return;
    }
    unsafe { core::arch::asm!("wfi", options(nostack)) };
}

#[inline]
pub(crate) extern "C" fn disable_local_irq_save() -> usize {
    compiler_fence(Ordering::SeqCst);
    let old: usize;
    unsafe {
        core::arch::asm!("csrrci {old}, mstatus, {bit}",
                         bit = const MSTATUS_MIE,
                         old = out(reg) old,
                         options(nostack),
        )
    };
    old
}

#[inline]
/// # Safety
/// Restore only a matching mask saved on this CPU, respecting live IRQ guards.
pub(crate) unsafe extern "C" fn enable_local_irq_restore(old: usize) {
    unsafe {
        core::arch::asm!("csrw mstatus, {old}", old = in(reg) old,
                         options(nostack))
    };
    compiler_fence(Ordering::SeqCst);
}

#[inline]
pub extern "C" fn current_sp() -> usize {
    let x: usize;
    unsafe { core::arch::asm!("mv {}, sp", out(reg) x, options(nostack, nomem)) };
    x
}

/// The privilege level the interrupted context was running at.
///
/// `mstatus.MPP` holds the privilege `mret` will return to. `0b00` is U-mode,
/// which is the only distinction the trap handler needs: it separates a user
/// syscall or fault from an internal kernel one.
#[inline]
pub(crate) fn previous_privilege() -> usize {
    let mstatus: usize;
    unsafe { core::arch::asm!("csrr {}, mstatus", out(reg) mstatus, options(nostack, nomem)) };
    mstatus & MSTATUS_MPP_MASK
}

/// Install the incoming thread's user page table.
///
/// Cross-arch entry point: the scheduler and the boot/exec paths call
/// `arch::switch_user_address_space` uniformly. The kernel runs in M-mode,
/// which is never translated, so `satp` is only ever observed by U-mode — this
/// is what makes the incoming thread's address space live before `mret`.
///
/// `prev`/`next` are the outgoing/incoming thread's roots (`None` for a
/// kernel/idle thread, which parks the CPU in bare mode).
#[cfg(target_arch = "riscv64")]
#[inline]
pub(crate) fn switch_user_address_space(
    prev: Option<crate::mm::PhysicalAddress>,
    next: Option<crate::mm::PhysicalAddress>,
) {
    let _ = prev;
    let satp = match next {
        Some(root) => mmu::satp_sv39(root.into_raw()),
        // Bare mode: no translation, which is all M-mode needs and what a
        // kernel thread's "no address space" maps to.
        None => 0,
    };
    unsafe {
        core::arch::asm!(
            // Order the table install before any translated fetch, and flush
            // stale TLB entries for the outgoing space.
            "csrw satp, {satp}",
            "sfence.vma zero, zero",
            satp = in(reg) satp,
            options(nostack),
        );
    }
}

pub(crate) extern "C" fn ecall_switch_context_with_hook(hook: *mut ContextSwitchHookHolder) {
    unsafe {
        core::arch::asm!(
            "ecall",
            in("a0") hook as usize,
            in("a7") NR_SWITCH,
            options(nostack),
        )
    }
}

#[inline(always)]
pub(crate) extern "C" fn switch_context_with_hook(hook: *mut ContextSwitchHookHolder) {
    ecall_switch_context_with_hook(hook)
}

#[inline(always)]
#[allow(clippy::empty_loop)]
pub(crate) extern "C" fn restore_context_with_hook(hook: *mut ContextSwitchHookHolder) -> ! {
    switch_context_with_hook(hook);
    unreachable!("Should have switched to another thread");
}

// This context is used when we are performing context switching in
// thread mode or in the first level ISR.
#[cfg_attr(target_pointer_width = "64", repr(C, align(16)))]
#[cfg_attr(target_pointer_width = "32", repr(C, align(8)))]
#[derive(Default, Debug)]
pub(crate) struct Context {
    pub ra: usize,
    pub mepc: usize,
    pub gp: usize,
    pub tp: usize,
    pub t0: usize,
    pub t1: usize,
    pub t2: usize,
    pub fp: usize,
    pub a0: usize,
    pub a1: usize,
    pub a2: usize,
    pub a3: usize,
    pub a4: usize,
    pub a5: usize,
    pub a6: usize,
    pub a7: usize,
    pub t3: usize,
    pub t4: usize,
    pub t5: usize,
    pub t6: usize,
    pub s1: usize,
    pub s2: usize,
    pub s3: usize,
    pub s4: usize,
    pub s5: usize,
    pub s6: usize,
    pub s7: usize,
    pub s8: usize,
    pub s9: usize,
    pub s10: usize,
    pub s11: usize,
    /// The trap-time value of `mscratch`.
    ///
    /// The kernel keeps `mscratch` pointing at the top of the current thread's
    /// kernel stack while user code runs, and at zero while the kernel itself
    /// runs. The trap entry swaps `sp` with it, so after the swap this CSR holds
    /// the interrupted **user** `sp` — which is what has to go back into `sp`
    /// before `mret`. Saving it in the frame is what makes that recoverable
    /// across a context switch.
    ///
    /// It reuses the slot that used to be pure alignment padding. With
    /// `mstatus` below the struct is 136 B on rv32 (8-aligned) and 272 B on
    /// rv64 (16-aligned, a whole number of 16-byte units, so `repr(C, align(16))`
    /// adds no hidden tail) and every `addi sp, sp, -{stack_size}` in the trap
    /// path keeps the stack aligned.
    pub mscratch: usize,
    /// `mstatus` as it was when the trap landed.
    ///
    /// `MPP` is the privilege `mret` returns to, and it is **global** hardware
    /// state, not thread state: the trap overwrites it, and a context switch
    /// between handler and return would otherwise carry the outgoing thread's
    /// privilege into the incoming one — a kernel thread resuming in U-mode on
    /// a user page table, or a user thread resuming in M-mode with no
    /// translation at all. Saving it in the frame is what makes the privilege
    /// part of the thread's context.
    ///
    /// The value is exactly what `mret` needs back: `MIE` cleared (hardware does
    /// that on trap), `MPIE` holding the pre-trap `MIE`, `MPP` holding the
    /// pre-trap privilege.
    pub mstatus: usize,
}

#[repr(C, align(16))]
#[derive(Default, Debug)]
pub(crate) struct IsrContext {
    pub mstatus: usize,
    pub mcause: usize,
    pub mtval: usize,
    pub mepc: usize,
}

impl Context {
    #[inline]
    pub(crate) fn init(&mut self) -> &mut Self {
        self.gp = Self::__global_pointer();
        // First entry of a kernel thread: `mret` must land back in M-mode with
        // interrupts enabled (`mret` reloads `MIE` from `MPIE`).
        self.mstatus = MSTATUS_MPP_M | MSTATUS_MPIE;
        self
    }

    #[inline]
    pub(crate) fn __global_pointer() -> usize {
        let gp_val: usize;
        unsafe {
            core::arch::asm!("la {}, __global_pointer$", out(reg) gp_val,
                             options(nostack, nomem))
        }
        gp_val
    }

    // We are following C-ABI, since Rust ABI is not stabilized.
    // FIXME: rustc miscompiles it if inlined.
    #[inline(never)]
    pub(crate) fn set_return_address(&mut self, pc: usize) -> &mut Self {
        self.mepc = pc;
        self
    }

    #[inline(never)]
    pub(crate) fn set_arg(&mut self, index: usize, val: usize) -> &mut Self {
        match index {
            0 => self.a0 = val,
            1 => self.a1 = val,
            2 => self.a2 = val,
            3 => self.a3 = val,
            4 => self.a4 = val,
            5 => self.a5 = val,
            6 => self.a6 = val,
            7 => self.a7 = val,
            _ => {}
        }
        self
    }

    /// First entry of a user thread: resume at `pc` in U-mode on `sp`.
    ///
    /// `mepc` is where `mret` lands; `mscratch` carries the user stack pointer,
    /// which the shared trap-return path swaps into `sp` just before `mret`.
    /// Every other register stays at the zeroed frame the thread builder handed
    /// us, which is exactly what a program's `_start` expects.
    #[cfg(target_arch = "riscv64")]
    pub(crate) fn init_user(&mut self, pc: usize, sp: usize) -> &mut Self {
        self.init();
        self.mepc = pc;
        self.mscratch = sp;
        // `mret` returns to `MPP` and reloads `MIE` from `MPIE`. Without this
        // the thread would enter U-mode... never: `MPP` would still hold the
        // M-mode value `bootstrap` left, and the "user" program would run with
        // full machine privileges — `satp` ignored, PMP not checked, every CSR
        // writable. The whole privilege boundary would be decoration.
        self.mstatus = USER_MSTATUS;
        self
    }

    #[cfg(target_arch = "riscv64")]
    pub(crate) fn replace_current_user_image(&mut self, entry: usize, stack: usize) {
        // `execve` does not return: it repoints this saved frame instead, so the
        // `mret` that ends the syscall lands at the new program's entry on its
        // own stack. A fresh image starts with a clean register file — `gp`
        // included, since a user program derives its own from its link-time
        // symbols.
        *self = Self {
            mepc: entry,
            mscratch: stack,
            mstatus: USER_MSTATUS,
            ..Self::default()
        };
    }

    #[cfg(not(target_arch = "riscv64"))]
    pub(crate) fn replace_current_user_image(&mut self, _entry: usize, _stack: usize) {
        // 32-bit boards have no MMU and no user-mode execution support.
        unimplemented!("user image replacement is not supported on 32-bit RISC-V")
    }

    /// The live U-mode syscall-return frame on this hart.
    ///
    /// `trap_entry` records the pointer it built; this only reads it. Deriving
    /// the address from stack bounds instead would depend on the thread
    /// builder's padding, which changes the moment `Context` grows a field.
    #[cfg(target_arch = "riscv64")]
    pub(crate) fn current_el0_svc_frame() -> *mut Context {
        let frame = current_trap_frame();
        debug_assert!(!frame.is_null(), "no trap frame on this hart");
        frame
    }
}

/// Device-tree blob address passed in `a1` by the RISC-V boot protocol.
///
/// RV64-only: `boot.rs` needs the FDT pointer whenever virtio is enabled, on
/// any RV64 board. Per the RISC-V boot protocol the DTB may be repositioned
/// (e.g. based on RAM size), so its address cannot be hardcoded; capturing it
/// from `a1` benefits all RV64 platforms, not just QEMU. RV32 does not enable
/// virtio, so this whole facility is gated out there and `bootstrap` stays
/// byte-for-byte unchanged on RV32.
/// An `AtomicUsize` rather than `static mut`: every hart stores the same DTB
/// address during boot, and `static mut` would be a data race under Rust's
/// memory model on an SMP (`-smp 32`) machine. Relaxed ordering is enough —
/// publication happens-before `init()` runs, and the value is written once.
///
/// `link_section = ".data"` is load-bearing, not decoration: a zero-initialized
/// static would otherwise land in `.bss`, and `bootstrap` runs *before*
/// `init_runtime`→`init_bss` zeroes that range. The kernel would then read 0
/// back and quietly skip virtio. It is pinned to `.data` for the same reason
/// `INIT_BSS_DONE`/`INIT_VFS_DONE` in `boot.rs` are.
#[cfg(target_arch = "riscv64")]
#[unsafe(link_section = ".data")]
static BOOT_DTB_ADDR: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// Return the boot-time device-tree blob address captured from `a1`.
#[cfg(target_arch = "riscv64")]
pub(crate) fn boot_dtb_addr() -> *const u8 {
    BOOT_DTB_ADDR.load(core::sync::atomic::Ordering::Relaxed) as *const u8
}

/// RV64 entry: the boot protocol passes `a0 = hart id`, `a1 = DTB address`.
/// Taking them as `extern "C"` parameters makes the compiler load `a1` as the
/// second argument — no inline asm hard-references a caller-saved register,
/// which the compiler is free to clobber in the prologue. `arch_bootstrap!`
/// reaches `call bootstrap` having touched only gp/sp/t0/t1, so a0/a1 are
/// exactly what firmware left. Each hart stores the same value atomically.
#[cfg(target_arch = "riscv64")]
pub(crate) extern "C" fn bootstrap(_hart_id: usize, dtb: usize) {
    BOOT_DTB_ADDR.store(dtb, core::sync::atomic::Ordering::Relaxed);
    bootstrap_csr_setup();
}

/// RV32 entry: unchanged from the original — no DTB capture, no parameters,
/// so the generated code is byte-for-byte identical on 32-bit targets.
#[cfg(not(target_arch = "riscv64"))]
pub(crate) extern "C" fn bootstrap() {
    bootstrap_csr_setup();
}

/// Shared CSR setup, inlined into each `bootstrap` above. Kept as a separate
/// `#[inline(always)]` fn only to avoid duplicating the asm blocks; it emits
/// no stand-alone symbol and each caller gets the original instruction sequence.
#[inline(always)]
fn bootstrap_csr_setup() {
    // PMP must be programmed on every hart before U-mode can touch anything:
    // RISC-V checks PMP *before* translation, and a U-mode access matching no
    // entry fails outright no matter how correct the page table is. This is the
    // only code guaranteed to run on every hart before the scheduler exists.
    //
    // SAFETY: early boot, before any thread can enter U-mode.
    #[cfg(target_arch = "riscv64")]
    unsafe {
        pmp::open_user_window()
    };

    #[cfg(has_mie)]
    unsafe {
        core::arch::asm!(
            "csrs mstatus, {mstatus}",
            "csrs mie, {mie}",
            mstatus = in(reg) MSTATUS_MPP_M | MSTATUS_MPIE,
            mie = in(reg) MIE_MTIE|MIE_MSIE|MIE_MEIE,
            options(nostack),
        )
    };
    #[cfg(not(has_mie))]
    unsafe {
        core::arch::asm!(
            "csrs mstatus, {mstatus}",
            mstatus = in(reg) MSTATUS_MPP_M | MSTATUS_MPIE,
            options(nostack),
        )
    };
}

pub(crate) extern "C" fn start_schedule(cont: extern "C" fn() -> !) {
    let current = crate::scheduler::current_thread_ref();
    current.reset_saved_sp();
    let sp = current.saved_sp();
    unsafe {
        core::arch::asm!(
            "li ra, 0",
            "mv sp, {sp}",
            "jalr x0, {cont}, 0",
            sp = in(reg) sp,
            cont = in(reg) cont,
            options(noreturn),
        )
    }
}

#[inline(always)]
pub(crate) extern "C" fn current_cpu_id() -> usize {
    let id: usize;
    unsafe {
        core::arch::asm!("csrr {}, mhartid", out(reg) id,
                              options(nostack))
    };
    id
}

/// Cross-arch `arch::switch_user_address_space` stub for 32-bit RISC-V. Those
/// boards run M-mode only (no MMU, no user processes), so there is nothing to
/// switch. The function exists for ABI uniformity so the scheduler needs no
/// `#[cfg]`; both args are always `None`.
#[cfg(not(target_arch = "riscv64"))]
#[inline]
pub(crate) fn switch_user_address_space(
    _prev: Option<PhysicalAddress>,
    _next: Option<PhysicalAddress>,
) {
}

#[unsafe(naked)]
pub(crate) extern "C" fn switch_stack(
    to_sp: usize,
    cont: extern "C" fn(sp: usize, old_sp: usize),
) -> ! {
    unsafe {
        core::arch::naked_asm!(
            "
            mv t0, a1
            mv a1, sp
            mv sp, a0
            jalr x0, t0, 0
            "
        )
    }
}

pub(crate) extern "C" fn send_ipi(hart: usize) {
    boards::send_ipi(hart);
}
