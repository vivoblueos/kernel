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

use super::{SpinLockIrq, SpinLockIrqGuard};
use crate::{
    error::code,
    irq, scheduler,
    scheduler::{wait_queue, InsertMode, InsertModeTrait, WaitEntry, WaitQueue},
    thread,
    thread::{PendRef, Thread},
    time::Tick,
    types::{impl_simple_intrusive_adapter, Arc, ArcList, GenericList, Uint},
    with_iou,
};

impl_simple_intrusive_adapter!(OffsetOfSemaNode, Semaphore, sema_node);
pub(crate) type SemaList = ArcList<Semaphore, OffsetOfSemaNode>;
type SemaNode = <SemaList as GenericList>::Node;

struct SemaphoreState {
    counter: Uint,
    pending: WaitQueue,
}

impl SemaphoreState {
    #[inline(always)]
    fn try_acquire(&mut self) -> bool {
        if self.counter == 0 {
            return false;
        }
        self.counter -= 1;
        true
    }
}

#[derive(Debug)]
pub struct Semaphore {
    state: SpinLockIrq<SemaphoreState>,
    // Self-referential intrusive node, mirroring `Mutex::mutex_node`, so that a
    // `&Semaphore` on a wait path can reconstruct the owning `Arc<Semaphore>`
    // via `SemaList::clone_from`. This is the handle `release_pending_blocker`
    // uses to unlink a dying thread's `WaitEntry` before the thread is
    // force-freed.
    sema_node: SemaNode,
}

/// A priority wait queue for a condition managed by the caller. Keep the
/// semaphore private: its Arc owns the wait entries' host for thread cleanup,
/// but no permit operations or resets can race with this queue.
pub(crate) struct WaitChannel(Arc<Semaphore>);

impl WaitChannel {
    pub(crate) fn new() -> Self {
        Self(Semaphore::create())
    }

    /// Check under the queue lock to close the check-to-suspend window.
    /// The predicate runs with local IRQs masked and must not block.
    #[cold]
    pub(crate) fn wait_until(&self, mut ready: impl FnMut() -> bool) {
        debug_assert!(!irq::is_in_irq());
        let w = self.0.state.lock();
        assert!(self.0.wait_slow::<scheduler::InsertByPrio>(w, |_| ready()));
    }

    #[cold]
    pub(crate) fn notify_one(&self) {
        Semaphore::wake_waiter(self.0.state.lock());
    }
}

impl Semaphore {
    pub const fn new() -> Self {
        Self {
            state: SpinLockIrq::new(SemaphoreState {
                counter: 1,
                pending: WaitQueue::new(),
            }),
            sema_node: SemaNode::new(),
        }
    }

    /// Wrap a freshly-constructed semaphore in an `Arc` and finalize it, mirroring
    /// `Mutex::create`. Any semaphore whose blocking wait paths may be entered
    /// must be `Arc`-loaded so that `arc_self` can safely reconstruct the handle
    /// (see the safety note on `arc_self`).
    pub fn create() -> Arc<Self> {
        let sema = Arc::new(Self::new());
        sema.init(1);
        sema
    }

    /// Reconstruct the owning `Arc<Semaphore>` from a `&self` that lives inside a
    /// `TinyArcInner<Semaphore>` (i.e. was produced by `create()` / `Arc::new`).
    /// # Safety
    /// Mirrors `Mutex`'s `MutexList::clone_from(&self.mutex_node)`: the caller
    /// must guarantee `self` is embedded in an `Arc`-allocated `Semaphore`, not a
    /// stack/inline object. All production wait paths go through the adapter's
    /// `Arc`-stored host; tests that block must use `create()` / `Arc::new`.
    #[inline]
    fn arc_self(&self) -> Arc<Self> {
        // SAFETY: `sema_node` is an inline field reachable from the
        // `Arc`-allocated `Semaphore`; `clone_from` re-derives the `Arc` by
        // bumping the strong count, same contract as `MutexList::clone_from`.
        unsafe { SemaList::clone_from(&self.sema_node) }
    }

    pub fn init(&self, counter: Uint) -> bool {
        let mut w = self.state.lock();
        w.counter = counter;
        w.pending.init()
    }

    pub fn count(&self) -> Uint {
        // SAFETY: only read the counter under its protecting lock.
        unsafe { self.state.with_irqsave(|state| state.counter) }
    }

    /// Access pending waiters with the semaphore locked and local IRQs masked.
    pub(crate) fn with_wait_queue<R>(&self, f: impl FnOnce(&mut WaitQueue) -> R) -> R {
        f(&mut self.state.lock().pending)
    }

    #[inline(always)]
    pub fn try_acquire<M>(&self) -> bool
    where
        M: InsertModeTrait,
    {
        self.acquire_timeout::<M>(Tick(0))
    }

    pub fn try_acquire_nowait(&self) -> bool {
        let Some(mut w) = self.state.try_lock() else {
            return false;
        };
        w.try_acquire()
    }

    #[inline(always)]
    pub fn acquire_notimeout<M>(&self) -> bool
    where
        M: InsertModeTrait,
    {
        debug_assert!(!irq::is_in_irq());
        let mut w = self.state.lock();
        if w.try_acquire() {
            return true;
        }
        self.wait_slow::<M>(w, SemaphoreState::try_acquire)
    }

    // Keep wait-entry/timer setup out of the uncontended path's stack frame.
    // The existing payload borrow and IRQ lease are passed in, never reacquired.
    #[cold]
    #[inline(never)]
    fn wait_slow<'a, M>(
        &'a self,
        mut w: SpinLockIrqGuard<'a, SemaphoreState>,
        mut ready: impl FnMut(&mut SemaphoreState) -> bool,
    ) -> bool
    where
        M: InsertModeTrait,
    {
        loop {
            #[cfg(debugging_scheduler)]
            {
                use crate::arch;
                crate::debug!(
                    "[C#{}:0x{:x}] reads counter to acquire: {}",
                    arch::current_cpu_id(),
                    Thread::id(&scheduler::current_thread()),
                    w.counter,
                );
            }
            if ready(&mut w) {
                return true;
            }
            with_iou!(|borrowed_wait_entry| {
                let this_thread = scheduler::current_thread_with(w.irq_guard());
                let mut wait_entry = WaitEntry::new(this_thread.clone());
                borrowed_wait_entry =
                    wait_queue::insert(&mut w.pending, &mut wait_entry, M::MODE).unwrap();
                // Record this semaphore as the host this thread is pending on,
                // so `release_pending_blocker` can unlink our `WaitEntry` if
                // we are force-freed while still suspended. Cleared once we
                // resume.
                let _old = this_thread
                    .replace_pending_blocker(Some(Arc::new(PendRef::Sema(self.arc_self()))));
                let timeout = scheduler::suspend_me_for(Tick::MAX, Some(w));
                debug_assert!(!timeout);
                w = self.state.lock();
                borrowed_wait_entry = w.pending.pop(borrowed_wait_entry).unwrap();
                let _old = this_thread.replace_pending_blocker(None);
                // ERESET injected by reset()/delete()? Bail out.
                if wait_entry.thread.take_wait_error() != 0 {
                    return false;
                }
            });
        }
    }

    pub fn acquire_timeout<M>(&self, mut ticks: Tick) -> bool
    where
        M: InsertModeTrait,
    {
        debug_assert!(!irq::is_in_irq());
        let mut w = self.state.lock();
        let mut start = Tick::now();
        loop {
            #[cfg(debugging_scheduler)]
            {
                use crate::arch;
                crate::trace!(
                    "[TH:0x{:x}] reads counter to acquire: {}",
                    scheduler::current_thread_id(),
                    w.counter,
                );
            }
            if w.try_acquire() {
                return true;
            }
            // Don't bother to suspend further.
            if ticks.0 == 0 {
                return false;
            }
            let timeout;
            with_iou!(|borrowed_wait_entry| {
                let this_thread = scheduler::current_thread_with(w.irq_guard());
                let mut wait_entry = WaitEntry::new(this_thread.clone());
                borrowed_wait_entry =
                    wait_queue::insert(&mut w.pending, &mut wait_entry, M::MODE).unwrap();
                // See `acquire_notimeout`: record this semaphore as the pending
                // host for the duration of the suspend, then clear on resume.
                let _old = this_thread
                    .replace_pending_blocker(Some(Arc::new(PendRef::Sema(self.arc_self()))));
                timeout = scheduler::suspend_me_for(ticks, Some(w));
                w = self.state.lock();
                borrowed_wait_entry = w.pending.pop(borrowed_wait_entry).unwrap();
                let _old = this_thread.replace_pending_blocker(None);
                // ERESET injected by reset()/delete()? Bail out.
                if wait_entry.thread.take_wait_error() != 0 {
                    return false;
                }
            });
            if timeout {
                return false;
            }
            if ticks != Tick::MAX {
                let now = Tick::now();
                ticks = ticks.since(now.since(start));
                start = now;
            }
        }
    }

    pub fn acquire<M>(&self, timeout: Tick) -> bool
    where
        M: InsertModeTrait,
    {
        if timeout.0 == 0 {
            return self.acquire_notimeout::<M>();
        };
        self.acquire_timeout::<M>(timeout)
    }

    #[inline]
    pub fn release(&self) {
        // SAFETY: only inspect the queue and update the protected counter.
        // Leave it untouched on a miss; the owning path rechecks under lock.
        #[cfg(not(debugging_scheduler))]
        if unsafe {
            self.state.with_irqsave(|state| {
                if !state.pending.is_empty() {
                    return false;
                }
                state.counter += 1;
                true
            })
        } {
            return;
        }

        let mut w = self.state.lock();
        #[cfg(debugging_scheduler)]
        {
            use crate::arch;
            crate::trace!(
                "[TH:0x{:x}] reads counter to release: {}",
                scheduler::current_thread_id(),
                w.counter,
            );
        }
        w.counter += 1;
        if w.pending.is_empty() {
            return;
        }
        Self::wake_waiter(w);
    }

    #[cold]
    #[inline(never)]
    fn wake_waiter(w: SpinLockIrqGuard<'_, SemaphoreState>) {
        let mut woken = false;
        for next in w.pending.iter() {
            if scheduler::wake_suspended_thread_with(&next.thread, w.irq_guard()).is_ok() {
                woken = true;
                break;
            }
            #[cfg(debugging_scheduler)]
            {
                use crate::arch;
                crate::trace!(
                    "[TH:0x{:x}] Failed to enqueue 0x{:x}, state: {}",
                    scheduler::current_thread_id(),
                    Thread::id(&next.thread),
                    next.thread.state()
                );
            }
        }
        drop(w);
        if woken {
            scheduler::yield_me_now_or_later();
        }
    }

    pub fn reset(&self) -> usize {
        let mut w = self.state.lock();
        w.counter = 0;
        // reset() does NOT yield (unlike delete()) — asymmetry is intentional.
        let woken = wait_queue::wake_up_all_with_error(&mut w.pending, code::ERESET.to_errno());
        drop(w);
        woken
    }

    /// Wake all waiters with ERESET and yield. Call before dropping the Arc;
    /// unlike `reset()`, yields so woken waiters run before return.
    pub fn delete(&self) {
        let mut w = self.state.lock();
        w.counter = 0;
        let _woken = wait_queue::wake_up_all_with_error(&mut w.pending, code::ERESET.to_errno());
        drop(w);
        scheduler::yield_me_now_or_later();
    }
}

impl !Send for Semaphore {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        scheduler::{InsertByPrio, InsertMode, InsertToEnd},
        sync::{wait_until, wake},
        types::Arc,
    };
    use blueos_test_macro::test;
    use core::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn test_semaphore_init() {
        let semaphore = Semaphore::new();

        // Test initialization
        let result = semaphore.init(2);
        assert!(result);
        assert_eq!(semaphore.count(), 2);

        // Test multiple initializations
        let result2 = semaphore.init(3);
        assert!(!result2);
    }

    #[test]
    fn test_semaphore_count() {
        let semaphore = Semaphore::create();
        semaphore.init(5);

        // Test semaphore number count
        assert_eq!(semaphore.count(), 5);
    }

    #[test]
    fn test_semaphore_try_acquire_success() {
        let semaphore = Semaphore::create();
        semaphore.init(3);

        // Test successful acquisition
        let result = semaphore.try_acquire::<InsertToEnd>();
        assert!(result);
        assert_eq!(semaphore.count(), 2);

        // Test multiple successful acquisitions
        let result2 = semaphore.try_acquire::<InsertToEnd>();
        assert!(result2);
        assert_eq!(semaphore.count(), 1);

        let result3 = semaphore.try_acquire::<InsertToEnd>();
        assert!(result3);
        assert_eq!(semaphore.count(), 0);
    }

    #[test]
    fn test_semaphore_try_acquire_failure() {
        let semaphore = Semaphore::create();
        semaphore.init(1);

        // Acquire the only available resource
        let result = semaphore.try_acquire::<InsertToEnd>();
        assert!(result);
        assert_eq!(semaphore.count(), 0);

        // Try to acquire when counter is 0
        let result2 = semaphore.try_acquire::<InsertToEnd>();
        assert!(!result2);
        assert_eq!(semaphore.count(), 0);
    }

    #[test]
    fn test_semaphore_acquire_notimeout() {
        let semaphore = Semaphore::create();
        semaphore.init(2);

        // Test successful acquisition without timeout
        let result = semaphore.acquire_notimeout::<InsertToEnd>();
        assert!(result);
        assert_eq!(semaphore.count(), 1);

        // Test second acquisition
        let result2 = semaphore.acquire_notimeout::<InsertToEnd>();
        assert!(result2);
        assert_eq!(semaphore.count(), 0);
    }

    #[test]
    fn test_semaphore_acquire_timeout_success() {
        let semaphore = Semaphore::create();
        semaphore.init(2);

        // Test successful acquisition with timeout
        let result = semaphore.acquire_timeout::<InsertToEnd>(Tick(100));
        assert!(result);
        assert_eq!(semaphore.count(), 1);

        // Test second acquisition
        let result2 = semaphore.acquire_timeout::<InsertToEnd>(Tick(100));
        assert!(result2);
        assert_eq!(semaphore.count(), 0);
    }

    #[test]
    fn test_semaphore_acquire_none() {
        let semaphore = Semaphore::create();
        semaphore.init(2);

        // Test acquire with None timeout (should call acquire_notimeout)
        let result = semaphore.acquire::<InsertToEnd>(Tick::MAX);
        assert!(result);
        assert_eq!(semaphore.count(), 1);
    }

    #[test]
    fn test_semaphore_acquire_some() {
        let semaphore = Semaphore::create();
        semaphore.init(2);

        // Test acquire with Some timeout (should call acquire_timeout)
        let result = semaphore.acquire::<InsertToEnd>(Tick(100));
        assert!(result);
        assert_eq!(semaphore.count(), 1);
    }

    #[test]
    fn test_semaphore_release_basic() {
        let semaphore = Semaphore::create();
        semaphore.init(2);

        // Test basic release
        semaphore.release();
        assert_eq!(semaphore.count(), 3);

        // Test multiple releases
        semaphore.release();
        assert_eq!(semaphore.count(), 4);
    }

    #[test]
    fn test_semaphore_release_after_acquire() {
        let semaphore = Semaphore::create();
        semaphore.init(1);

        // Acquire the resource
        let result = semaphore.try_acquire::<InsertToEnd>();
        assert!(result);
        assert_eq!(semaphore.count(), 0);

        // Release the resource
        semaphore.release();
        assert_eq!(semaphore.count(), 1);

        // Should be able to acquire again
        let result2 = semaphore.try_acquire::<InsertToEnd>();
        assert!(result2);
        assert_eq!(semaphore.count(), 0);
    }

    #[cfg(cortex_m)]
    #[test]
    fn test_semaphore_release_without_waiters_does_not_schedule() {
        use cortex_m::peripheral::SCB;

        let semaphore = Semaphore::create();
        semaphore.init(0);
        let _guard = crate::support::DisableInterruptGuard::new();
        let was_pending = SCB::is_pendsv_pending();
        SCB::clear_pendsv();
        semaphore.release();
        let scheduled = SCB::is_pendsv_pending();
        if was_pending {
            SCB::set_pendsv();
        }
        assert!(!scheduled);
        assert_eq!(semaphore.count(), 1);
    }

    #[test]
    fn test_semaphore_release_wakes_waiter() {
        use crate::types::Arc;
        use core::sync::atomic::{AtomicUsize, Ordering};

        let semaphore = Arc::new(Semaphore::create());
        semaphore.init(0);
        let acquired = Arc::new(AtomicUsize::new(0));
        let worker_semaphore = semaphore.clone();
        let worker_acquired = acquired.clone();
        let worker = thread::spawn(move || {
            assert!(worker_semaphore.acquire_notimeout::<InsertToEnd>());
            worker_acquired.store(1, Ordering::Release);
            crate::sync::wake(&worker_acquired);
        })
        .unwrap();
        while worker.state() != thread::SUSPENDED {
            scheduler::relinquish_me();
        }
        assert_eq!(acquired.load(Ordering::Acquire), 0);
        semaphore.release();
        crate::sync::wait_until(1, &acquired);
        assert_eq!(semaphore.count(), 0);
    }

    #[cfg(target_board = "qemu_mps2_an385")]
    #[test]
    fn test_semaphore_irq_wakes_waiter() {
        use crate::{arch::irq, boards::config::GPIO0_7_IRQn};
        use core::sync::atomic::AtomicBool;
        use cortex_m::peripheral::NVIC;

        crate::static_arc! {
            SEMAPHORE(Semaphore, Semaphore::new()),
        }
        static RELEASED_IN_IRQ: AtomicBool = AtomicBool::new(false);

        // GPIO0 pin 7 (IRQ 31) is unused on the AN385 test board.
        struct ReleaseFromIrq;
        #[blueos_macro::interrupt(no = 31)]
        static HANDLER: ReleaseFromIrq = ReleaseFromIrq;

        impl blueos_hal::isr::IsrDesc for ReleaseFromIrq {
            fn service_isr(&self) {
                let _trace = crate::irq::IrqTrace::new(GPIO0_7_IRQn);
                SEMAPHORE.release();
                RELEASED_IN_IRQ.store(irq::is_irq_active(GPIO0_7_IRQn), Ordering::Release);
            }
        }

        assert!(SEMAPHORE.init(0));
        assert!(!irq::is_irq_enabled(GPIO0_7_IRQn));
        let priority = irq::get_irq_priority(GPIO0_7_IRQn);
        irq::enable_irq_with_priority(GPIO0_7_IRQn, irq::Priority::Normal);

        let waiter = scheduler::current_thread();
        let deadline = Tick::after(Tick(100));
        thread::spawn(move || {
            while !deadline.is_elapsed() {
                if waiter.state() == thread::SUSPENDED && !SEMAPHORE.state.lock().pending.is_empty()
                {
                    NVIC::pend(GPIO0_7_IRQn);
                    break;
                }
                scheduler::suspend_me_for::<()>(Tick(1), None);
            }
        })
        .unwrap();

        let acquired = SEMAPHORE.acquire_timeout::<InsertToEnd>(Tick(100));
        irq::disable_irq(GPIO0_7_IRQn);
        irq::set_irq_priority(GPIO0_7_IRQn, priority);
        assert!(acquired);
        assert!(RELEASED_IN_IRQ.load(Ordering::Acquire));
        assert_eq!(SEMAPHORE.count(), 0);
    }

    #[test]
    fn test_semaphore_acquire_release_cycle() {
        let semaphore = Semaphore::create();
        semaphore.init(1);

        // Complete cycle: acquire -> release -> acquire
        let result1 = semaphore.try_acquire::<InsertToEnd>();
        assert!(result1);
        assert_eq!(semaphore.count(), 0);

        semaphore.release();
        assert_eq!(semaphore.count(), 1);

        let result2 = semaphore.try_acquire::<InsertToEnd>();
        assert!(result2);
        assert_eq!(semaphore.count(), 0);
    }

    #[test]
    fn test_semaphore_multiple_operations() {
        let semaphore = Semaphore::create();
        semaphore.init(3);

        // Multiple acquire operations
        assert!(semaphore.try_acquire::<InsertToEnd>());
        assert_eq!(semaphore.count(), 2);

        assert!(semaphore.try_acquire::<InsertToEnd>());
        assert_eq!(semaphore.count(), 1);

        assert!(semaphore.try_acquire::<InsertToEnd>());
        assert_eq!(semaphore.count(), 0);

        // Try to acquire when empty
        assert!(!semaphore.try_acquire::<InsertToEnd>());
        assert_eq!(semaphore.count(), 0);

        // Release operations
        semaphore.release();
        assert_eq!(semaphore.count(), 1);

        semaphore.release();
        assert_eq!(semaphore.count(), 2);

        // Should be able to acquire again
        assert!(semaphore.try_acquire::<InsertToEnd>());
        assert_eq!(semaphore.count(), 1);
    }

    #[test]
    fn test_semaphore_edge_cases() {
        // Test with maximum value
        let semaphore = Semaphore::create();
        semaphore.init(10);

        // Should be able to acquire
        let result = semaphore.try_acquire::<InsertToEnd>();
        assert!(result);
        assert_eq!(semaphore.count(), 9);

        // Test release to maximum
        semaphore.release();
        assert_eq!(semaphore.count(), 10);
    }

    #[test]
    fn test_semaphore_concurrent_simulation() {
        let semaphore = Semaphore::create();
        semaphore.init(2);

        // Simulate concurrent access pattern
        // Thread 1: acquire
        assert!(semaphore.try_acquire::<InsertToEnd>());
        assert_eq!(semaphore.count(), 1);

        // Thread 2: acquire
        assert!(semaphore.try_acquire::<InsertToEnd>());
        assert_eq!(semaphore.count(), 0);

        // Thread 3: try to acquire (should fail)
        assert!(!semaphore.try_acquire::<InsertToEnd>());
        assert_eq!(semaphore.count(), 0);

        // Thread 1: release
        semaphore.release();
        assert_eq!(semaphore.count(), 1);

        // Thread 3: should be able to acquire now
        assert!(semaphore.try_acquire::<InsertToEnd>());
        assert_eq!(semaphore.count(), 0);
    }

    #[test]
    fn test_semaphore_consecutive_releases() {
        // Regression test for a lost wakeup: if two permits are released
        // before the first woken waiter can consume one, counter is already
        // nonzero on the second release, but another pending waiter must still
        // be woken.

        // The first two workers consume the initial permits. The other two
        // workers then block in the semaphore wait queue.
        let semaphore = Arc::new(Semaphore::new());
        assert!(semaphore.init(2));

        let successful_acquires = Arc::new(AtomicUsize::new(0));
        let finished_workers = Arc::new(AtomicUsize::new(0));

        for _ in 0..4 {
            let semaphore = semaphore.clone();
            let successful_acquires = successful_acquires.clone();
            let finished_workers = finished_workers.clone();
            crate::thread::spawn(move || {
                if semaphore.acquire_timeout::<InsertToEnd>(Tick(100)) {
                    successful_acquires.fetch_add(1, Ordering::Release);
                }
                finished_workers.fetch_add(1, Ordering::Release);
                wake(&finished_workers);
            })
            .expect("failed to spawn semaphore waiter");
        }

        // Make sure two workers consumed the initial permits and the other
        // two are suspended in the semaphore wait queue.
        while semaphore.state.lock().pending.iter().count() != 2 {
            scheduler::yield_me();
        }

        // Keep the first woken waiter from consuming its permit before the
        // second release. This deterministically creates the sequence:
        // counter 0 -> 1 (wake A) -> 2 (must wake B).
        let preempt_guard = Thread::try_preempt_me();
        assert!(preempt_guard.preemptable());
        semaphore.release();
        semaphore.release();
        drop(preempt_guard);

        // Wait for every worker to finish before checking the final state.
        wait_until(4, &finished_workers);
        // All four workers must acquire a permit: two consume the initial
        // permits, and both waiters consume the consecutively released ones.
        assert_eq!(successful_acquires.load(Ordering::Acquire), 4);
        assert_eq!(semaphore.count(), 0);
    }

    #[test]
    fn test_semaphore_delete_wakes_waiter_with_ereset() {
        // delete() on a zero-count sem must wake a blocked acquire with ERESET,
        // making it return false. The only path returning false is the bail-out,
        // so observing false proves the injection landed.
        let semaphore = Arc::new(Semaphore::create());
        semaphore.init(0);
        // 0 = blocked, 1 = acquired, 2 = bailed out (ERESET)
        let observed = Arc::new(AtomicUsize::new(0));
        let worker_semaphore = semaphore.clone();
        let worker_observed = observed.clone();
        let worker = thread::spawn(move || {
            let got = worker_semaphore.acquire_notimeout::<InsertToEnd>();
            worker_observed.store(if got { 1 } else { 2 }, Ordering::Release);
            wake(&worker_observed);
        })
        .unwrap();
        // Wait until the worker has parked.
        while worker.state() != thread::SUSPENDED {
            scheduler::relinquish_me();
        }
        assert_eq!(observed.load(Ordering::Acquire), 0);
        semaphore.delete();
        wait_until(2, &observed);
        assert_eq!(observed.load(Ordering::Acquire), 2);
    }
}
