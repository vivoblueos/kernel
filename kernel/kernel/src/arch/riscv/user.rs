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

//! RV64-only user/kernel boundary: privilege, address-space switching, the
//! U-mode boot entry, and the per-hart syscall-return frame.
//!
//! Everything here is compiled only on `target_arch = "riscv64"` (see the
//! `mod user` declaration in `super`). RV32 boards keep their original
//! byte-for-byte `bootstrap` and M-mode-only path in `mod.rs`. The parent
//! module re-exports this one with `pub use user::*`, so every external path
//! (`arch::switch_user_address_space`, `$crate::arch::riscv::bootstrap`,
//! `boot::boot_dtb_addr`, ...) resolves exactly as before.

use super::{
    bootstrap_csr_setup, current_cpu_id, mmu, pmp, Context, MSTATUS_MPIE, MSTATUS_MPP_MASK,
    MSTATUS_MPP_U, NUM_CORES,
};
use crate::mm::PhysicalAddress;
use core::sync::atomic::{AtomicUsize, Ordering};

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
#[inline]
pub(crate) fn switch_user_address_space(
    prev: Option<PhysicalAddress>,
    next: Option<PhysicalAddress>,
) {
    // Same root (including the common kernel-thread → kernel-thread case, both
    // `None`) means `satp` already holds the right table. Writing it and
    // flushing the whole TLB on every preemption buys nothing: `sfence.vma
    // zero, zero` invalidates every entry of every ASID, and with ASIDs unused
    // (always 0) a kernel-only workload would pay it once per tick per hart.
    if prev == next {
        return;
    }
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

impl Context {
    /// First entry of a user thread: resume at `pc` in U-mode on `sp`.
    ///
    /// `mepc` is where `mret` lands; `mscratch` carries the user stack pointer,
    /// which the shared trap-return path swaps into `sp` just before `mret`.
    /// Every other register stays at the zeroed frame the thread builder handed
    /// us, which is exactly what a program's `_start` expects.
    pub(crate) fn init_user(&mut self, pc: usize, sp: usize) -> &mut Self {
        self.init();
        // `init` loads the kernel's `__global_pointer$` so a kernel thread can
        // run C-ABI code; a user program must not inherit it. Two reasons: it
        // hands U-mode a kernel image address for free, and `gp`-relative
        // addressing would let the first function that uses `%gp_rel` read
        // kernel `.sdata`. `replace_current_user_image` already zeroes it, so a
        // program started by `execve` and one started by `exec` would otherwise
        // disagree about the value.
        self.gp = 0;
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

    /// The live U-mode syscall-return frame on this hart.
    ///
    /// `trap_entry` records the pointer it built; this only reads it. Deriving
    /// the address from stack bounds instead would depend on the thread
    /// builder's padding, which changes the moment `Context` grows a field.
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
#[unsafe(link_section = ".data")]
static BOOT_DTB_ADDR: AtomicUsize = AtomicUsize::new(0);

/// Return the boot-time device-tree blob address captured from `a1`.
pub(crate) fn boot_dtb_addr() -> *const u8 {
    BOOT_DTB_ADDR.load(Ordering::Relaxed) as *const u8
}

/// RV64 entry: the boot protocol passes `a0 = hart id`, `a1 = DTB address`.
/// Taking them as `extern "C"` parameters makes the compiler load `a1` as the
/// second argument — no inline asm hard-references a caller-saved register,
/// which the compiler is free to clobber in the prologue. `arch_bootstrap!`
/// reaches `call bootstrap` having touched only gp/sp/t0/t1, so a0/a1 are
/// exactly what firmware left. Each hart stores the same value atomically.
pub(crate) extern "C" fn bootstrap(_hart_id: usize, dtb: usize) {
    BOOT_DTB_ADDR.store(dtb, Ordering::Relaxed);

    // PMP must be programmed on every hart before U-mode can touch anything:
    // RISC-V checks PMP *before* translation, and a U-mode access matching no
    // entry fails outright no matter how correct the page table is. This is the
    // only code guaranteed to run on every hart before the scheduler exists.
    // Kept here (rather than in the shared `bootstrap_csr_setup`) so RV32 keeps
    // its original instruction sequence byte-for-byte.
    //
    // SAFETY: early boot, before any thread can enter U-mode.
    unsafe { pmp::open_user_window() };

    bootstrap_csr_setup();
}
