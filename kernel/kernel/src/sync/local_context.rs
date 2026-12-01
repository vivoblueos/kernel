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

//! CPU-local execution leases. All bookkeeping is protected by the kernel IRQ
//! mask. No allocation, thread reference counting, or atomic RMW is required.
#[cfg(smp)]
use crate::types::NotSend;
use crate::{arch, support::PerCpu, types::NotThreadSafe};
use core::{
    cell::Cell,
    sync::atomic::{compiler_fence, Ordering},
};

const CPUS: usize = blueos_kconfig::CONFIG_NUM_CORES as usize;
#[cfg(not(smp))]
const _: () = assert!(CPUS == 1, "the local lock backend requires exactly one CPU");

struct CpuStates(PerCpu<CpuState, CPUS>);

// SAFETY: each CPU accesses only its own cells via state(), with kernel
// IRQs masked. Boot code only takes the address of its assigned slot.
unsafe impl Sync for CpuStates {}

static STATES: CpuStates = CpuStates(PerCpu::new([const { CpuState::new() }; CPUS]));

struct CpuState {
    irq_depth: Cell<usize>,
    preempt_depth: Cell<usize>,
    saved_irq_state: Cell<usize>,
    reschedule_pending: Cell<bool>,
}

impl CpuState {
    const fn new() -> Self {
        Self {
            irq_depth: Cell::new(0),
            preempt_depth: Cell::new(0),
            saved_irq_state: Cell::new(0),
            reschedule_pending: Cell::new(false),
        }
    }

    #[inline(always)]
    fn record_irq(&self, old: usize) {
        let depth = self
            .irq_depth
            .get()
            .checked_add(1)
            .unwrap_or_else(|| invalid_context());
        self.irq_depth.set(depth);
        if depth == 1 {
            self.saved_irq_state.set(old);
        }
    }

    #[inline(always)]
    fn disable_preempt(&self) {
        let depth = self
            .preempt_depth
            .get()
            .checked_add(1)
            .unwrap_or_else(|| invalid_context());
        self.preempt_depth.set(depth);
    }

    #[inline(always)]
    fn enable_preempt(&self) -> bool {
        let remaining = self
            .preempt_depth
            .get()
            .checked_sub(1)
            .expect("unbalanced preemption lease");
        self.preempt_depth.set(remaining);
        self.take_pending_reschedule()
    }

    /// Consume a deferred yield only after the last execution guard is released.
    #[inline(always)]
    fn take_pending_reschedule(&self) -> bool {
        if self.reschedule_pending.get()
            && self.irq_depth.get() == 0
            && self.preempt_depth.get() == 0
        {
            self.reschedule_pending.set(false);
            true
        } else {
            false
        }
    }
}

#[cold]
fn invalid_context() -> ! {
    // Do not enter the ordinary logger or panic handler from an excluded IRQ.
    core::intrinsics::abort()
}

#[cfg(cortex_m)]
#[inline(always)]
fn admit() {
    let ipsr: u32;
    unsafe {
        core::arch::asm!(
            "mrs {}, ipsr",
            out(reg) ipsr,
            options(nomem, nostack, preserves_flags)
        );
    }
    let exception = ipsr & 0x1ff;
    if exception != 0 {
        admit_exception(exception);
    }

    #[cold]
    fn admit_exception(exception: u32) {
        use crate::arch::irq;
        use cortex_m::peripheral::{scb::SystemHandler, SCB};

        match exception {
            // SVC is synchronous. Borrow-state/lease updates never invoke SVC
            // or callbacks. The actual switch gateway separately checks leases.
            11 | 14 => {}
            15 => {
                if unsafe { SCB::get_priority(SystemHandler::SysTick) }
                    < irq::IRQ_PRIORITY_FOR_SCHEDULER
                {
                    invalid_context();
                }
            }
            n if n >= 16 => {
                if irq::get_irq_priority(irq::IrqNumber::new((n - 16) as u16))
                    < irq::IRQ_PRIORITY_FOR_SCHEDULER
                {
                    invalid_context();
                }
            }
            _ => invalid_context(),
        }
    }
}

/// Called on each CPU after entering the EL1 high mapping, before board init.
#[cfg(target_arch = "aarch64")]
pub(crate) fn init_el1_cpu_state() {
    let id = arch::current_cpu_id();
    if id >= CPUS {
        invalid_context();
    }
    let slot = core::ptr::from_ref(STATES.0.get(id));
    unsafe {
        core::arch::asm!(
            "msr tpidr_el1, {}",
            "isb",
            in(reg) slot,
            options(nostack, preserves_flags)
        );
    }
}

/// # Safety
/// Stay on the current CPU with kernel IRQs masked while accessing this slot.
#[inline(always)]
unsafe fn state() -> &'static CpuState {
    // This kernel runs at EL1 or EL2. Testing the upper EL bit keeps the
    // common EL1 path to a single conditional branch.
    #[cfg(all(target_arch = "aarch64", smp))]
    if core::intrinsics::likely(arch::aarch64::virt::get_current_el() < 2) {
        let slot: *const CpuState;
        // Each host CPU installs its own slot at boot and restores it on guest exit.
        unsafe {
            core::arch::asm!("mrs {}, tpidr_el1", out(reg) slot, options(nomem, nostack, preserves_flags));
            return &*slot;
        }
    }

    // On AArch64 EL2, TPIDR_EL1 can still belong to the guest.
    // UP has one slot. Skip hart ID and EL checks while IRQs are masked.
    #[cfg(not(smp))]
    {
        debug_assert_eq!(arch::current_cpu_id(), 0);
        STATES.0.get(0)
    }
    #[cfg(smp)]
    STATES.0.get(arch::current_cpu_id())
}

#[inline(always)]
fn mask_irqs() -> usize {
    #[cfg(cortex_m)]
    admit();
    arch::disable_local_irq_save()
}

/// One CPU-local, counted mask of kernel interrupts. A borrow proves the mask
/// stays active. The last owner restores the state saved by the first.
#[derive(Debug)]
#[must_use]
pub struct DisableInterruptGuard(NotThreadSafe);

impl DisableInterruptGuard {
    #[cfg_attr(smp, inline(always))]
    #[cfg_attr(not(smp), inline)]
    pub fn new() -> Self {
        let old = mask_irqs();
        // SAFETY: kernel IRQs are masked on this CPU.
        unsafe { state() }.record_irq(old);
        Self(NotThreadSafe)
    }

    /// A busy UP lock needs no depth change or deferred yield.
    #[cfg(not(smp))]
    #[inline(always)]
    pub(super) fn try_lock_local(held: &Cell<bool>) -> Option<Self> {
        let old = mask_irqs();
        if held.get() {
            // SAFETY: this restores the mask just saved on this CPU.
            unsafe { arch::enable_local_irq_restore(old) };
            return None;
        }
        held.set(true);
        // SAFETY: kernel IRQs are masked on this CPU.
        unsafe { state() }.record_irq(old);
        Some(Self(NotThreadSafe))
    }
}

impl Drop for DisableInterruptGuard {
    #[inline(always)]
    fn drop(&mut self) {
        #[cfg(cortex_m)]
        admit();

        // SAFETY: this guard owns a counted mask on its original CPU.
        let s = unsafe { state() };
        let n = s.irq_depth.get();
        assert!(n != 0, "unbalanced IRQ lease");
        s.irq_depth.set(n - 1);
        if n != 1 {
            return;
        }
        let old = s.saved_irq_state.get();
        let kick = s.take_pending_reschedule();
        compiler_fence(Ordering::SeqCst);
        // SAFETY: the final owner restores the mask saved by the first.
        unsafe { arch::enable_local_irq_restore(old) };
        if kick {
            crate::scheduler::yield_me_now_or_later();
        }
    }
}

/// Keeps the current CPU in this execution context while permitting kernel IRQs.
#[cfg(smp)]
#[derive(Debug)]
#[must_use]
pub struct PreemptDisabled(NotSend);

#[cfg(smp)]
impl PreemptDisabled {
    #[inline(always)]
    pub(super) fn new() -> Self {
        with_masked_state(|s, _| s.disable_preempt());
        Self(NotSend)
    }
}

#[cfg(smp)]
impl Drop for PreemptDisabled {
    #[inline(always)]
    fn drop(&mut self) {
        if with_masked_state(|s, _| s.enable_preempt()) {
            crate::scheduler::yield_me_now_or_later();
        }
    }
}

// On UP, serialize the busy bit with IRQ-side try_lock in the same short
// masked interval as the depth update. IRQs may run during the payload borrow.
#[cfg(not(smp))]
#[inline(always)]
pub(super) fn try_lock_preempt(held: &Cell<bool>) -> bool {
    with_masked_state(|s, _| {
        if held.get() {
            return false;
        }
        s.disable_preempt();
        held.set(true);
        true
    })
}

/// # Safety
/// End exactly one successful `try_lock_preempt` on this CPU, with the same
/// flag, after the last use of the protected data.
#[cfg(not(smp))]
#[inline(always)]
pub(super) unsafe fn unlock_preempt(held: &Cell<bool>) {
    if with_masked_state(|s, _| {
        held.set(false);
        s.enable_preempt()
    }) {
        crate::scheduler::yield_me_now_or_later();
    }
}

/// Run a bounded operation with this CPU's kernel IRQs masked.
///
/// # Safety
/// The operation must not schedule, enable IRQs, release a pre-existing IRQ
/// guard, or let a new execution guard escape. The scheduler cannot see this mask.
#[inline]
pub(crate) unsafe fn with_saved_irq_flags<R>(f: impl FnOnce(usize) -> R) -> R {
    #[must_use]
    struct RestoreFlags(usize);

    impl Drop for RestoreFlags {
        #[inline]
        fn drop(&mut self) {
            // SAFETY: private to this scope, on the CPU that saved the flags.
            unsafe { arch::enable_local_irq_restore(self.0) };
        }
    }

    let flags = RestoreFlags(mask_irqs());
    f(flags.0)
}

#[inline]
fn with_masked_state<R>(f: impl FnOnce(&CpuState, usize) -> R) -> R {
    // SAFETY: private callers only inspect or update CPU-local scalars.
    unsafe { with_saved_irq_flags(|old| f(state(), old)) }
}

/// Whether this CPU has an owning IRQ guard or a preemption guard. A blocking
/// adapter must check this before temporarily enabling IRQs for a foreign caller.
#[inline]
pub fn execution_guard_held() -> bool {
    with_masked_state(|s, _| s.irq_depth.get() != 0 || s.preempt_depth.get() != 0)
}

#[inline]
pub(crate) fn defer_if_held() -> bool {
    with_masked_state(|s, _| {
        let held = s.irq_depth.get() != 0 || s.preempt_depth.get() != 0;
        if held {
            s.reschedule_pending.set(true);
        }
        held
    })
}

// An exception return that will unmask interrupts must not invalidate an IRQ
// proof, including one leaked by a handler. Plain guards permit interrupts.
#[inline]
pub(crate) fn assert_irqs_can_enable() {
    assert!(
        with_masked_state(|s, _| s.irq_depth.get() == 0),
        "live IRQ guard at exception return"
    );
}

pub(crate) fn assert_can_suspend(queue_owns_irq: bool) {
    let ok = with_masked_state(|s, old| {
        let resume_mask = if queue_owns_irq {
            s.saved_irq_state.get()
        } else {
            old
        };
        #[cfg(cortex_m)]
        let resumes_enabled = resume_mask == 0;
        #[cfg(any(target_arch = "riscv32", target_arch = "riscv64"))]
        let resumes_enabled = resume_mask & (1 << 3) != 0;
        #[cfg(target_arch = "aarch64")]
        let resumes_enabled = resume_mask & (1 << 7) == 0;
        s.irq_depth.get() == usize::from(queue_owns_irq)
            && s.preempt_depth.get() == 0
            && resumes_enabled
    });
    assert!(ok, "cannot suspend while other execution leases are held");
}

pub(crate) fn assert_can_switch() {
    assert!(
        !execution_guard_held(),
        "cannot switch while an execution lease is held"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sync::SpinLock;
    use blueos_test_macro::test;

    #[test]
    fn test_scoped_irq_flags_restore() {
        assert!(arch::local_irq_enabled());
        // SAFETY: both scopes only inspect the hardware mask and local guard depth.
        unsafe {
            with_saved_irq_flags(|_| {
                assert!(!arch::local_irq_enabled());
                with_saved_irq_flags(|_| assert!(!arch::local_irq_enabled()));
                assert!(!arch::local_irq_enabled());
                assert_eq!(state().irq_depth.get(), 0);
            });
        }
        assert!(arch::local_irq_enabled());

        let semaphore = crate::sync::Semaphore::new();
        assert!(semaphore.init(0));
        let irq = DisableInterruptGuard::new();
        assert!(defer_if_held());
        semaphore.release();
        assert_eq!(semaphore.count(), 1);
        assert!(!arch::local_irq_enabled());
        assert!(with_masked_state(|s, _| s.reschedule_pending.get()));
        drop(irq);
        assert!(arch::local_irq_enabled());
        assert!(!with_masked_state(|s, _| s.reschedule_pending.get()));
    }

    #[test]
    fn test_cpu_local_guard_counts() {
        let lock = SpinLock::new(());
        assert!(arch::local_irq_enabled());
        let irq = DisableInterruptGuard::new();
        let preempt = lock.lock();
        let inner = DisableInterruptGuard::new();
        drop(irq);
        assert!(!arch::local_irq_enabled());
        assert!(defer_if_held());
        drop(inner);
        assert!(arch::local_irq_enabled());
        assert!(with_masked_state(|s, _| s.reschedule_pending.get()));
        drop(preempt);
        assert!(!execution_guard_held());
        assert!(!with_masked_state(|s, _| s.reschedule_pending.get()));

        let irq = DisableInterruptGuard::new();
        let preempt = lock.lock();
        assert!(defer_if_held());
        drop(preempt);
        assert!(!arch::local_irq_enabled());
        assert!(with_masked_state(|s, _| s.reschedule_pending.get()));
        drop(irq);
        assert!(arch::local_irq_enabled());
        assert!(!with_masked_state(|s, _| s.reschedule_pending.get()));
    }
}
