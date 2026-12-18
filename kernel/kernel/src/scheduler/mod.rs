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

extern crate alloc;
use crate::{
    allocator,
    arch::{self, Context},
    signal,
    support::DisableInterruptGuard,
    sync::{local_context, SpinLockIrqGuard},
    thread,
    thread::{Entry, GlobalQueueVisitor, Thread, ThreadNode},
    time,
    time::{
        timer,
        timer::{Timer, TimerCallback, TimerMode, TimerNode},
        timer_manager::Iou as TimerIou,
        Tick,
    },
    types::{Arc, IlistHead, Uint},
    with_iou,
};
use alloc::boxed::Box;
use core::{
    intrinsics::unlikely,
    mem::MaybeUninit,
    sync::atomic::{compiler_fence, AtomicBool, AtomicU8, AtomicUsize, Ordering},
};
pub use global_scheduler::*;
pub(crate) use wait_queue::*;

mod global_scheduler;
mod idle;
pub use idle::{
    current_idle_thread, current_idle_thread_ref, get_idle_thread, get_idle_thread_ref,
};
pub mod wait_queue;

static READY_CORES: AtomicU8 = AtomicU8::new(0);
// `Thread::id` of the thread in `RUNNING_THREADS[i]`, for other cores to read:
// `RUNNING_THREADS[i]` itself is only accessed by core `i`.
pub(super) static RUNNING_THREAD_IDS: [AtomicUsize; blueos_kconfig::CONFIG_NUM_CORES as usize] =
    [const { AtomicUsize::new(0) }; blueos_kconfig::CONFIG_NUM_CORES as usize];
const NUM_CORES: usize = blueos_kconfig::CONFIG_NUM_CORES as usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum InsertMode {
    /// Insert by priority
    InsertByPrio = 0,
    /// Append to end
    InsertToEnd = 1,
}

impl InsertMode {
    /// Convert InsertMode to u8 const
    pub const fn as_u8(self) -> u8 {
        self as u8
    }
}

/// Const type for InsertByPrio
pub struct InsertByPrio;
impl InsertByPrio {
    pub const MODE: InsertMode = InsertMode::InsertByPrio;
    pub const VALUE: u8 = 0;
}

/// Const type for InsertToEnd
pub struct InsertToEnd;
impl InsertToEnd {
    pub const MODE: InsertMode = InsertMode::InsertToEnd;
    pub const VALUE: u8 = 1;
}

/// Trait for InsertMode const types
pub trait InsertModeTrait {
    const MODE: InsertMode;
}

impl InsertModeTrait for InsertByPrio {
    const MODE: InsertMode = InsertMode::InsertByPrio;
}

impl InsertModeTrait for InsertToEnd {
    const MODE: InsertMode = InsertMode::InsertToEnd;
}

pub(crate) static mut RUNNING_THREADS: [MaybeUninit<ThreadNode>; NUM_CORES] =
    [const { MaybeUninit::zeroed() }; NUM_CORES];
static mut PER_CPU_TIMER: [MaybeUninit<Timer>; NUM_CORES] =
    [const { MaybeUninit::zeroed() }; NUM_CORES];

pub(crate) fn init() {
    idle::init_idle_threads();
    global_scheduler::init();
    init_timers();
}

fn init_timers() {
    for pct in unsafe { &mut PER_CPU_TIMER }.iter_mut().take(NUM_CORES) {
        let mut tm = Timer::new();
        pct.write(tm);
    }
}

fn set_per_cpu_timer(id: usize, deadline: Tick) {
    debug_assert_ne!(deadline, Tick::MAX);
    debug_assert!(!arch::local_irq_enabled());
    unsafe {
        let iou = TimerIou::from_mut(PER_CPU_TIMER[id].assume_init_mut());
        timer::remove_hard_timer(iou);
        let tm_mut = PER_CPU_TIMER[id].assume_init_mut();
        tm_mut.reset();
        let TimerMode::Deadline(d) = &mut tm_mut.mode else {
            panic!("PER_CPU_TIMER is in a wrong mode")
        };
        *d = deadline;
        let _ = timer::add_hard_timer(tm_mut).unwrap();
    }
}

fn set_current_timer(deadline: Tick) {
    set_per_cpu_timer(arch::current_cpu_id(), deadline);
}

pub(crate) struct ContextSwitchHookHolder {
    next_thread: *const Thread,
}

impl ContextSwitchHookHolder {
    pub fn new(next_thread: ThreadNode) -> Self {
        Self {
            next_thread: unsafe { Arc::into_raw(next_thread) },
        }
    }

    pub unsafe fn next_thread(&self) -> &Thread {
        unsafe { &*self.next_thread }
    }
}

fn prepare_signal_handling(t: &ThreadNode) {
    // Save the context being restored first.
    let mut l = t.lock();
    if !l.activate_signal_context() {
        return;
    };
    let ctx = l.saved_sp() as *mut arch::Context;
    let ctx = unsafe { &mut *ctx };
    // Update ctx so that signal context will be restored.
    ctx.set_return_address(arch::switch_stack as *const () as usize)
        .set_arg(0, l.signal_handler_sp())
        .set_arg(1, signal::handler_entry as *const () as usize);
}

#[inline]
pub(crate) fn spin_until_ready_to_run(t: &Thread) -> usize {
    let mut saved_sp;
    loop {
        saved_sp = t.saved_sp();
        if saved_sp != 0 {
            break;
        }
        core::hint::spin_loop();
    }
    saved_sp
}

// Must use next's thread's stack or system stack to execute this function.
// We assume this hook is invoked with local irq disabled.
pub(crate) extern "C" fn save_context_finish_hook(
    hook: &mut ContextSwitchHookHolder,
    old_sp: usize,
) -> usize {
    // We must be careful that the last use of the `hook` must happen-before
    // setting the prev thread's saved_sp since the `hook` is still on the stack
    // of the prev thread. To resolve race condition of the stack, we first take
    // the ownership of all pending actions in the `hook`, so that these actions
    // are on current stack.
    // FIXME: We must be careful about performance issue of Option::take, since besides
    // loading content from the Option, storing None into the Option also happens.
    let next = unsafe { Arc::from_raw(hook.next_thread) };
    switch_current_thread(next, old_sp)
}

/// Resolve the user address-space root a thread runs under, if any.
///
/// A user thread runs in its owning process's address space; kernel/idle
/// threads own none. This is the per-thread authority for what `TTBR0_EL1`
/// should hold while the thread is running — the scheduler derives both the
/// outgoing (`prev`) and incoming (`next`) roots from the threads themselves,
/// so `arch::switch_user_address_space` needs no per-CPU cache of its own.
/// The arch layer's `Some(root)`/`None` match encodes the user/kernel split.
#[cfg(user_mode)]
fn thread_as_root(t: &Thread) -> Option<crate::mm::PhysicalAddress> {
    if t.kind() == thread::ThreadKind::User {
        t.process().map(|p| p.address_space().root_address())
    } else {
        None
    }
}

fn switch_current_thread(next: ThreadNode, old_sp: usize) -> usize {
    #[cfg(round_robin)]
    let now = Tick::now();
    #[cfg(round_robin)]
    {
        next.set_this_round_start_at(now);
        let time_slices = next.refresh_time_slices();
        let deadline = now.add(time_slices);
        set_current_timer(deadline);
    }
    #[cfg(thread_stats)]
    let cycles = time::current_clock_cycles();
    #[cfg(thread_stats)]
    next.lock().set_start_cycles(cycles);
    let next_id = Thread::id(&next);
    let next_priority = next.priority();
    let next_saved_sp = spin_until_ready_to_run(&next);
    next.clear_saved_sp();
    // Reprogram per-thread MPU guard before restoring `next` context so the
    // upcoming PSP run is checked against the correct stack region.
    #[cfg(all(target_arch = "arm", use_mpu, mpu_stack_guard))]
    arch::mpu::update_thread_stack_guard(&next);
    let ok = next.transfer_state(thread::READY, thread::RUNNING);
    debug_assert_eq!(ok, Ok(()));
    #[cfg(user_mode)]
    let next_as_root = thread_as_root(&next);
    let mut old = set_current_thread(next);
    #[cfg(user_mode)]
    arch::switch_user_address_space(thread_as_root(&old), next_as_root);
    #[cfg(thread_stats)]
    old.lock().increment_cycles(cycles);
    #[cfg(debugging_scheduler)]
    crate::trace!(
        "Switching from 0x{:x}: {{ SP: 0x{:x} PRI: {} }} to 0x{:x}: {{ SP: 0x{:x} PRI: {} }}",
        Thread::id(&old),
        old.saved_sp(),
        old.priority(),
        next_id,
        next_saved_sp,
        next_priority,
    );
    #[cfg(round_robin)]
    {
        let start = old.this_round_start_at();
        let elapsed = now.since(start);
        old.elapse_time_slices(elapsed);
    }
    if old.state() == thread::RETIRED {
        cleanup_retired_thread(&mut old);
    }
    old.set_saved_sp(old_sp);
    next_saved_sp
}

// Keep exit cleanup out of the hot switch path to reduce its stack usage.
#[cold]
#[inline(never)]
fn cleanup_retired_thread(old: &mut ThreadNode) {
    log::info!(
        "thread [0x{:x}] {} retired",
        Thread::id(old),
        old.kind_to_str()
    );
    // Keep the caller's ownership and finish cleanup before publishing saved_sp.
    GlobalQueueVisitor::remove(old);
    #[cfg(enable_process)]
    if let Some(process) = old.process() {
        process.remove_thread(old);
        if process.has_no_threads() {
            crate::process::ProcessManager::get().destroy_process(process.pid());
        }
    }
    if ThreadNode::strong_count(old) != 1 {
        // TODO: Add warning log that there are still references to the old thread.
    }
    // End the Thread lock before either executing or posting the callback.
    let cleanup = old.lock().take_cleanup();
    if let Some(cleanup) = cleanup {
        match cleanup {
            thread::Cleanup::Deferred(cleanup) => thread::post_deferred_cleanup(cleanup),
            thread::Cleanup::Inline(entry) => match entry {
                Entry::C(f) => f(),
                Entry::Closure(f) => f(),
                Entry::Posix(f, arg) => f(arg),
                #[cfg(user_mode)]
                Entry::User { .. } => {}
            },
        }
    };
}

// It's usually used in cortex-m's pendsv handler.
pub(crate) extern "C" fn relinquish_me_and_return_next_sp(old_sp: usize) -> usize {
    if local_context::defer_if_held() {
        return old_sp;
    }
    debug_assert_eq!(old_sp % core::mem::align_of::<Context>(), 0);
    debug_assert!(!arch::local_irq_enabled());
    debug_assert!(!crate::irq::is_in_irq());
    let old = current_thread_ref();
    debug_assert_eq!(old.preempt_count(), 0);
    let Some(next) = next_preferred_thread(old.priority(), PreferMode::StrictHigher) else {
        #[cfg(debugging_scheduler)]
        crate::trace!("[TH:0x{:x}] keeps running", Thread::id(old));
        return old_sp;
    };
    debug_assert_eq!(next.state(), thread::READY);
    if Thread::id(old) == Thread::id(idle::current_idle_thread_ref()) {
        let ok = old.transfer_state(thread::RUNNING, thread::READY);
        debug_assert_eq!(ok, Ok(()));
    } else {
        let ok = queue_ready_thread(thread::RUNNING, unsafe { Arc::clone_from(old) });
        debug_assert_eq!(ok, Ok(()));
    };
    switch_current_thread(next, old_sp)
}

pub fn retire_me() -> ! {
    local_context::assert_can_switch();
    let retiring = current_thread();
    #[cfg(procfs)]
    {
        use blueos_infra::no_let_underscore::IgnoreResult;
        crate::vfs::trace_thread_close(retiring.clone()).ignore_result();
    }
    // Disable local IRQ before releasing mutexes and transitioning the thread
    // to RETIRED. release_all_mutexes → reset → wake_up_all may wake a
    // higher-priority waiter, which triggers yield_me_now_or_later. Without
    // this guard, a timer interrupt could preempt the dying thread
    // mid-release and re-schedule it, causing transfer_state(RUNNING,
    // RETIRED) below to race with the re-queued RUNNING state on SMP, or the
    // assert to fire on UP (for ARM).
    arch::disable_irq_when_retiring();
    // Prevent the current thread from being preempted and switched to another
    // task during release_all_mutexes.
    retiring.disable_preempt();
    // Detach this thread's WaitEntry from its blocked host wait_queue and
    // clear pending_blocker; a leaked Arc<PendRef> otherwise resurfaces as a
    // slab-misalign free after Thread recycling.
    Thread::release_pending_blocker(&retiring);
    // Release every mutex this thread still holds. Without this, a thread
    // holding a Mutex at exit would strand all waiters.
    Thread::release_all_mutexes(&retiring);
    // Compute `next` after the releases: release_all_mutexes may wake a
    // higher-priority waiter that should become `next` instead of the
    // previously-highest ready thread.
    let next = next_ready_thread().unwrap_or_else(idle::current_idle_thread);
    debug_assert_eq!(next.state(), thread::READY);
    let mut hooks = ContextSwitchHookHolder::new(next);
    let ok = retiring.transfer_state(thread::RUNNING, thread::RETIRED);
    debug_assert_eq!(ok, Ok(()));
    // Drop the local Arc clone BEFORE switching away. The retired thread's
    // stack is freed by the next owner without unwinding, so any Arc on this
    // stack would never run Drop — leaving a stray strong ref that pins the
    // Thread (and its Stack) forever, leaking ~DEFAULT_STACK_SIZE per retire.
    // After this drop, the only strong refs left are GlobalQueue and
    // RUNNING_THREADS, both of which switch_context_with_hook reclaims on the
    // next thread's stack.
    drop(retiring);
    arch::switch_context_with_hook(&mut hooks as *mut _);
    unreachable!("Retired thread should not reach here")
}

fn inner_yield(next: ThreadNode) {
    let old = current_thread_ref();
    let mut hook_holder = ContextSwitchHookHolder::new(next);
    old.disable_preempt();
    if Thread::id(old) == Thread::id(idle::current_idle_thread_ref()) {
        let ok = old.transfer_state(thread::RUNNING, thread::READY);
        debug_assert_eq!(ok, Ok(()));
    } else {
        let ok = queue_ready_thread(thread::RUNNING, unsafe { Arc::clone_from(old) });
        debug_assert_eq!(ok, Ok(()));
    };
    arch::switch_context_with_hook(&mut hook_holder as *mut _);
    debug_assert!(arch::local_irq_enabled());
    old.finish_resumption();
}

pub fn yield_me() {
    local_context::assert_can_switch();
    // We don't allow thread yielding with irq disabled.
    // The scheduler assumes every thread should be resumed with local
    // irq enabled.
    debug_assert!(arch::local_irq_enabled());
    let Some(next) = next_ready_thread() else {
        return;
    };
    debug_assert_eq!(next.state(), thread::READY);
    inner_yield(next);
}

pub fn relinquish_me() {
    local_context::assert_can_switch();
    debug_assert!(arch::local_irq_enabled());
    let old = current_thread_ref();
    let Some(next) = next_preferred_thread(old.priority(), PreferMode::SameOrHigher) else {
        return;
    };
    debug_assert_eq!(next.state(), thread::READY);
    inner_yield(next);
}

pub fn suspend_me_for<T>(mut timeout: Tick, wq: Option<SpinLockIrqGuard<'_, T>>) -> bool {
    if timeout != Tick::MAX {
        timeout = Tick::after(timeout);
    }
    suspend_me_until(timeout, wq)
}

// FIXME: To support detaching a thread from a waitqueue or a sleepqueue on
// exception, we have to implement waking up the thread via signal. Currently,
// the timer is detached when the thread is re-scheduled, we have to implement
// detaching from a waitqueue uniformly.
pub fn suspend_me_until<T>(deadline: Tick, wq: Option<SpinLockIrqGuard<'_, T>>) -> bool {
    if unlikely(!is_schedule_ready()) {
        return false;
    }
    #[cfg(debugging_scheduler)]
    crate::trace!(
        "[TH:0x{:x}] is looking for the next thread",
        current_thread_id()
    );
    let old = current_thread_ref();
    local_context::assert_can_suspend(wq.is_some());
    let current_idle = idle::current_idle_thread_ref();
    debug_assert_ne!(Thread::id(old), Thread::id(current_idle));
    let next = match &wq {
        Some(queue) => global_scheduler::next_ready_thread_with(queue.irq_guard()),
        None => next_ready_thread(),
    }
    .unwrap_or_else(|| unsafe { Arc::clone_from(current_idle) });
    debug_assert_eq!(next.state(), thread::READY);
    #[cfg(debugging_scheduler)]
    crate::trace!(
        "[TH:0x{:x}] next thread is 0x{:x}",
        current_thread_id(),
        Thread::id(&next)
    );
    let mut hook_holder = ContextSwitchHookHolder::new(next);
    old.disable_preempt();
    let ok = old.transfer_state(thread::RUNNING, thread::SUSPENDED);
    debug_assert_eq!(ok, Ok(()));
    drop(wq);
    let mut reached_deadline = false;
    if deadline != Tick::MAX {
        with_iou!(|iou| {
            let mut tm = Timer::new();
            tm.mode = TimerMode::Deadline(deadline);
            tm.callback = TimerCallback::Resched(Some(unsafe { Arc::clone_from(old) }), false);
            iou = timer::add_hard_timer(&mut tm).unwrap();
            arch::switch_context_with_hook(&mut hook_holder as *mut _);
            iou = timer::remove_hard_timer(iou).unwrap();
            reached_deadline = match tm.callback {
                TimerCallback::Resched(_, timeout) => timeout,
                _ => false,
            };
        });
    } else {
        arch::switch_context_with_hook(&mut hook_holder as *mut _);
    }
    debug_assert!(arch::local_irq_enabled());
    old.finish_resumption();
    reached_deadline
}

// Yield me immediately if not in ISR, otherwise switch context on
// exiting of the inner most ISR. Or just do nothing if underling arch
// doesn't have good support of this semantics. Cortex-m's pendsv is
// perfectly meet this semantics.
pub fn yield_me_now_or_later() {
    if unlikely(!is_schedule_ready()) {
        return;
    }
    if local_context::defer_if_held() || current_thread_ref().preempt_count() != 0 {
        return;
    }
    // Skip the pendsv round-trip only when no same-or-higher-priority thread is
    // runnable: pendsv is not free, and critical-section exits call this at
    // high frequency even when the current thread will just resume. We must
    // yield to same-priority threads too, because arch::pend_switch_context's
    // non-IRQ path delegates to relinquish_me, which selects with
    // PreferMode::SameOrHigher. Restricting to strictly-higher priority strands
    // same-priority runnable threads in the ready queue (round_robin is off),
    // so their stacks are never freed and stress_barrier leaks ~126 KB and OOMs.
    match global_scheduler::highest_ready_priority() {
        Some(p) if p <= current_thread_ref().priority() => arch::pend_switch_context(),
        _ => {}
    }
}

pub fn wake_up_all(mut w: SpinLockIrqGuard<'_, WaitQueue>) -> usize {
    #[cfg(debugging_scheduler)]
    crate::trace!("[TH:0x{:x}] is waking up all threads", current_thread_id());
    let woken = wait_queue::wake_up_all(&mut w);
    drop(w);
    if woken > 0 {
        yield_me_now_or_later();
    }
    woken
}

// wake_up_all, but injects `err` into each woken waiter. Same post-wake yield.
pub fn wake_up_all_with_error(mut w: SpinLockIrqGuard<'_, WaitQueue>, err: i32) -> usize {
    #[cfg(debugging_scheduler)]
    crate::trace!(
        "[TH:0x{:x}] is waking up all threads with error {}",
        current_thread_id(),
        err
    );
    let woken = wait_queue::wake_up_all_with_error(&mut w, err);
    drop(w);
    if woken > 0 {
        yield_me_now_or_later();
    }
    woken
}

pub fn is_schedule_ready() -> bool {
    READY_CORES.load(Ordering::Acquire) != 0
}

pub fn wait_and_then_start_schedule() {
    while READY_CORES.load(Ordering::Acquire) == 0 {
        core::hint::spin_loop();
    }
    arch::start_schedule(schedule);
}

// Entry of system idle threads.
pub extern "C" fn schedule() -> ! {
    // Release: the cores waiting in `wait_and_then_start_schedule` read
    // `RUNNING_THREADS` once they see this, which core 0 wrote in `init`.
    READY_CORES.fetch_add(1, Ordering::Release);
    local_context::assert_can_switch();
    unsafe { arch::enable_local_irq() };
    debug_assert!(arch::local_irq_enabled());
    loop {
        yield_me();
        idle::get_idle_hook()();
    }
}

#[inline]
pub fn current_thread() -> ThreadNode {
    current_thread_with(&DisableInterruptGuard::new())
}

#[inline]
pub(crate) fn current_thread_with(_irq: &DisableInterruptGuard) -> ThreadNode {
    let my_id = arch::current_cpu_id();
    // SAFETY: The IRQ guard keeps the current CPU's running thread stable for the clone.
    unsafe { RUNNING_THREADS[my_id].assume_init_ref().clone() }
}

#[inline]
pub fn current_thread_ref() -> &'static Thread {
    // SAFETY: only read the current running-thread slot under the mask.
    unsafe {
        local_context::with_saved_irq_flags(|_| -> &'static Thread {
            RUNNING_THREADS[arch::current_cpu_id()].assume_init_ref()
        })
    }
}

#[inline]
pub fn current_thread_id() -> usize {
    // SAFETY: only read the ID while the current running-thread slot is stable.
    unsafe {
        local_context::with_saved_irq_flags(|_| {
            Thread::id(RUNNING_THREADS[arch::current_cpu_id()].assume_init_ref())
        })
    }
}

pub(crate) fn need_reschedule_at(moment: Tick) -> bool {
    #[cfg(not(round_robin))]
    return false;
    #[cfg(round_robin)]
    {
        let this_thread = current_thread_ref();
        if Thread::id(this_thread) == Thread::id(idle::current_idle_thread_ref()) {
            return false;
        }
        let start = this_thread.this_round_start_at();
        let elapsed = start.since(moment);
        elapsed.0 >= this_thread.remaining_time_slices().0
    }
}

fn set_current_thread(t: ThreadNode) -> ThreadNode {
    let _dig = DisableInterruptGuard::new();
    let my_id = arch::current_cpu_id();
    RUNNING_THREAD_IDS[my_id].store(Thread::id(&t), Ordering::Relaxed);
    let old = unsafe { core::mem::replace(RUNNING_THREADS[my_id].assume_init_mut(), t) };
    // Do not validate sp here, since we might be using system stack,
    // like on cortex-m platform.
    old
}

// Reads the id published by core `id` rather than `RUNNING_THREADS[id]`, which
// core `id` replaces concurrently. `IDLE_THREADS` does not change after `init`.
pub(crate) fn is_idle_core(id: usize) -> bool {
    let idle = unsafe { idle::IDLE_THREADS[id].assume_init_ref() };
    RUNNING_THREAD_IDS[id].load(Ordering::Relaxed) == Thread::id(idle)
}

pub(crate) fn notify_idle_cores(how_many: usize) {
    let this = arch::current_cpu_id();
    let mut notified = 0;
    for i in 0..NUM_CORES {
        if this == i || !is_idle_core(i) {
            continue;
        }
        arch::send_ipi(i);
        notified += 1;
        if notified == how_many {
            break;
        }
    }
}
