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

// This mutex implementation is basically following
// https://adastra-soft.com/priority-inheritance-mutex-algorithm/
// https://linuxdevices.org/ldfiles/misc/yodaiken-july02.pdf
//
// The implementation heavily relies on this invariance:
// When Mutex's inner spinlock is acquired and its owner is Non-None, the
// owner's `post` operation, in which `recover_priority` is performed, is
// anticipated. The net effect is when a thread is holding no mutex, its
// priority == its origin_priority.
//
// The implementation doesn't use nested critical region to ensure global
// consistency, instead it utilizes a local approach, while keeping the above
// invariance, to achieve a not bad result.

use super::{SpinLock, SpinLockGuard};
use crate::{
    irq,
    scheduler::{self, wait_queue, InsertMode, OffsetOfWait, WaitEntry, WaitQueue},
    thread::{self, Thread, ThreadNode},
    time,
    time::Tick,
    types::{
        impl_simple_intrusive_adapter, Arc, ArcCas, ArcList, ArcListIterator, GenericList,
        ThreadPriority, Uint,
    },
    with_iou,
};
use alloc::string::String;
use core::{
    cell::{Cell, UnsafeCell},
    ops::{Deref, DerefMut},
    sync::atomic::{AtomicU32, Ordering},
};

impl_simple_intrusive_adapter!(OffsetOfMutexNode, Mutex, mutex_node);
pub(crate) type MutexList = ArcList<Mutex, OffsetOfMutexNode>;
pub(crate) type MutexListIterator<'a> = ArcListIterator<'a, Mutex, OffsetOfMutexNode>;
type MutexNode = <MutexList as GenericList>::Node;

const CHAIN_LENGTH_LIMIT: usize = 4;

#[derive(Debug)]
pub struct Mutex {
    // We let the Spinlock protect the whole Mutex. Sort threads by priority.
    pending: SpinLock<WaitQueue>,
    nesting_count: Cell<Uint>,
    // FIXME: Can we reduce atomic ops by replacing it with Option<Cell<ThreadNode>>?
    owner: ArcCas<Thread>,
    mutex_node: MutexNode,
}

impl Mutex {
    pub const fn new() -> Self {
        Self {
            pending: SpinLock::new(WaitQueue::new()),
            nesting_count: Cell::new(0),
            owner: ArcCas::new(None),
            mutex_node: MutexNode::new(),
        }
    }

    pub fn init(&self) -> bool {
        self.pending.irqsave_lock().init()
    }

    pub fn waitqueue_guard(&self) -> SpinLockGuard<'_, WaitQueue> {
        self.pending.irqsave_lock()
    }

    pub fn count(&self) -> Uint {
        let _w = self.pending.irqsave_lock();
        self.nesting_count.get()
    }

    /// `true` when the calling thread holds this mutex at nesting depth > 1
    pub fn is_recursively_held(&self) -> bool {
        self.count() > 1
    }

    #[inline]
    fn nesting_count(&self) -> Uint {
        self.nesting_count.get()
    }

    #[inline]
    fn increment_nesting_count(&self) -> Uint {
        let old = self.nesting_count.get();
        self.nesting_count.set(old + 1);
        old
    }

    #[inline]
    fn decrement_nesting_count(&self) -> Uint {
        let old = self.nesting_count.get();
        self.nesting_count.set(old - 1);
        old
    }

    #[inline]
    fn replace_owner(&self, t: Option<ThreadNode>) -> Option<ThreadNode> {
        self.owner.swap(t, Ordering::Release)
    }

    #[inline]
    pub fn owner(&self) -> Option<ThreadNode> {
        self.owner.load(Ordering::Acquire)
    }

    pub fn create() -> Arc<Self> {
        let mutex = Arc::new(Self::new());
        mutex.init();
        mutex
    }

    pub fn pend_for(&self, mut ticks: Tick) -> bool {
        debug_assert!(!irq::is_in_irq());
        let this_thread = scheduler::current_thread();
        let this_mutex = unsafe { MutexList::clone_from(&self.mutex_node) };
        #[cfg(debugging_scheduler)]
        crate::trace!(
            "[PEND_FOR] TH:0x{:x} is getting the spinlock of mutex {:?}",
            Thread::id(&this_thread),
            self as *const _
        );
        let mut start = Tick::now();
        let mut w = self.pending.irqsave_lock();
        #[cfg(debugging_scheduler)]
        crate::trace!(
            "[PEND_FOR] TH:0x{:x} has got the spinlock of mutex {:?}",
            Thread::id(&this_thread),
            self as *const _
        );
        loop {
            if self.nesting_count() == 0 {
                self.increment_nesting_count();
                let old = self.replace_owner(Some(this_thread.clone()));
                debug_assert!(old.is_none());
                let mut guard = this_thread.lock();
                let ok = guard.add_acquired_mutex(this_mutex.clone());
                debug_assert!(ok);
                let _ = guard.replace_pending_blocker(None);
                #[cfg(debugging_scheduler)]
                crate::trace!(
                    "TH:0x{:x} @ P{} has got mutex {:?}",
                    Thread::id(&this_thread),
                    this_thread.priority(),
                    self as *const _
                );
                return true;
            }

            let Some(owner) = self.owner() else {
                panic!("When nesting count > 0, this mutex should be owned by a thread")
            };

            if Arc::is(&owner, &this_thread) {
                self.increment_nesting_count();
                return true;
            }

            if ticks.0 == 0 {
                this_thread.replace_pending_blocker(None);
                Self::recover_priority(&this_thread, &this_mutex);
                return false;
            }

            #[cfg(debugging_scheduler)]
            crate::trace!(
                "TH:0x{:x} @ P{} is entering inner mutex {:?}",
                Thread::id(&this_thread),
                this_thread.priority(),
                self as *const _
            );

            let timeout;
            (timeout, w) = Self::inner_pend_for(ticks, &this_mutex, w, &this_thread, &owner);
            if timeout {
                this_thread.replace_pending_blocker(None);
                Self::recover_priority(&this_thread, &this_mutex);
                return false;
            }
            if ticks != Tick::MAX {
                let now = Tick::now();
                ticks = ticks.since(now.since(start));
                start = now;
            }
        }
    }

    fn inner_pend_for<'a>(
        ticks: Tick,
        this_mutex: &'a Arc<Self>,
        mut this_lock: SpinLockGuard<'a, WaitQueue>,
        this_thread: &'a ThreadNode,
        owner_thread: &ThreadNode,
    ) -> (bool, SpinLockGuard<'a, WaitQueue>) {
        // Publish the wait edge before propagating priority. A concurrent donor
        // either sees this edge and follows it, or promotes us before we acquire
        // our thread lock below, so this walk observes the inherited priority.
        // The mutex's pending lock keeps its owner stable until we suspend.
        let old = this_thread
            .replace_pending_blocker(Some(Arc::new(thread::PendRef::Mutex(this_mutex.clone()))));
        #[cfg(debugging_scheduler)]
        crate::trace!(
            "TH:0x{:x} is pending on mutex {:?}",
            Thread::id(this_thread),
            this_mutex.deref() as *const _,
        );
        if let Some(check) = &old
            && let thread::PendRef::Mutex(m) = &**check
        {
            debug_assert!(Arc::is(m, this_mutex));
        };
        drop(old);
        // We walk along the blocking chain to scan no more than
        // CHAIN_LENGTH_LIMIT threads.
        let mut current_len = 0;
        let mut scanning_thread = owner_thread.clone();
        // `this_lock` should guarantee `promote_priority_to` happens-before
        // `recover_priority`. That's to say, when we are seeing the owner of
        // this mutex after spinlock this mutex, the owner hasn't run `post` yet
        // and `recover_priority` is anticipated. This should also apply to
        // others.
        //
        // Imagine we have a mutex chain, ( => stands for 'owned by', -> stands
        // for 'pending on') this_mutex => owner_thread -> m0 => t0 -> m1 => t1.
        // Whenever we meet a new mutex, we try to spinlock the mutex and
        // inspect its owner. After inspect its owner, we spinunlock the mutex
        // and spinlock the next mutex. The spinlock of this_mutex is kept being
        // held by this_thread during walking along this chain.
        let mut other_mutex = None;
        let mut other_lock = None;
        while current_len < CHAIN_LENGTH_LIMIT {
            current_len += 1;
            // Acquire lock on this_thread first, then scanning_thread.
            // This prevents race conditions in SMP environments.
            let this_guard = this_thread.lock();
            let mut scanning_guard = scanning_thread.lock();
            let scanning_prio = scanning_guard.priority();

            // Re-read current_priority after acquiring scanning_thread's lock
            // to get the most up-to-date value. Another thread might have
            // already promoted this_thread's priority.
            let current_priority = this_thread.priority();

            // We are holding the mutex's spinlock and the scanning thread is
            // its owner. It's safe to promote scanning thread's priority.
            // Skip if the target thread already has a higher priority (lower number)
            // than what we're trying to promote to. This handles the case where
            // another thread in the PI chain has already promoted the target.
            if current_priority < scanning_guard.priority() {
                scanning_guard.promote_priority_to(current_priority);
            }
            drop(scanning_guard);
            drop(this_guard);
            // FIXME: Adjust priority in RQ for the scanning_thread.
            other_lock = None;
            // Dispatch on the pending blocker: advance only when the scanning
            // thread is blocked on a Mutex (clone it, lock its pending queue,
            // read its owner). Break on None or any other PendRef variant —
            // those blockers belong to sync objects whose PI chains do not
            // extend through a Mutex.
            other_mutex = match scanning_thread.pending_blocker().as_deref() {
                Some(thread::PendRef::Mutex(m)) => Some(m.clone()),
                _ => None,
            };
            let Some(other_mutex_ref) = &other_mutex else {
                break;
            };
            if Arc::is(this_mutex, other_mutex_ref) {
                panic!("Cycle mutex detected!");
            }
            other_lock = Some(other_mutex_ref.pending.irqsave_lock());
            let Some(other_lock_ref) = &mut other_lock else {
                break;
            };
            // Adjust the position of the scanning thread in the WaitQueue.
            // Note: Even if adjust fails (e.g., thread already acquired the mutex),
            // we should continue to traverse the lock chain because the thread
            // may still need priority inheritance from other waiting threads.
            let _ = Self::adjust_wait_queue_position_by(
                current_priority,
                &scanning_thread,
                &other_mutex_ref.clone(),
                other_lock_ref,
            );
            let Some(other_thread) = other_mutex_ref.owner() else {
                break;
            };
            scanning_thread = other_thread;
        }
        drop(other_lock);
        drop(other_mutex);
        let timeout;
        with_iou!(|borrowed_wait_entry| {
            let mut wait_entry = WaitEntry::new(this_thread.clone());
            borrowed_wait_entry = wait_queue::insert(
                this_lock.deref_mut(),
                &mut wait_entry,
                InsertMode::InsertByPrio,
            )
            .unwrap();
            timeout = scheduler::suspend_me_for(ticks, Some(this_lock));
            this_lock = this_mutex.pending.irqsave_lock();
            borrowed_wait_entry = this_lock.pop(borrowed_wait_entry).unwrap();
        });
        (timeout, this_lock)
    }

    fn adjust_wait_queue_position_by(
        _target_prio: ThreadPriority,
        who: &ThreadNode,
        mutex: &Arc<Self>,
        mutex_lock: &mut SpinLockGuard<'_, WaitQueue>,
    ) -> bool {
        // Bind to a local: `pending_blocker()` returns an `Arc` by value that
        // the deref borrows from.
        let blocker = who.pending_blocker();
        let Some(thread::PendRef::Mutex(m)) = blocker.as_deref() else {
            return false;
        };
        if !Arc::is(mutex, m) {
            return false;
        }
        mutex_lock
            .reorder_chosen_value_by(wait_queue::compare_priority, |e| Arc::is(&e.thread, who))
    }

    pub fn post(&self) {
        debug_assert!(!irq::is_in_irq());
        let this_thread = scheduler::current_thread();
        {
            #[cfg(debugging_scheduler)]
            crate::trace!(
                "TH:0x{:x} is getting the spinlock of mutex {:?}",
                Thread::id(&this_thread),
                self as *const _
            );
            let mut this_lock = self.pending.irqsave_lock();
            #[cfg(debugging_scheduler)]
            crate::trace!(
                "TH:0x{:x} has got the spinlock of mutex {:?}",
                Thread::id(&this_thread),
                self as *const _
            );
            let Some(owner) = self.owner() else {
                debug_assert_eq!(self.nesting_count(), 0);
                log::warn!("The mutex is free, should not be released");
                return;
            };
            debug_assert_eq!(Thread::id(&owner), Thread::id(&this_thread));
            if self.decrement_nesting_count() > 1 {
                return;
            }
            let mut this_mutex = unsafe { MutexList::clone_from(&self.mutex_node) };
            for we in this_lock.iter() {
                let t = we.thread.clone();
                if scheduler::queue_ready_thread(thread::SUSPENDED, t).is_ok() {
                    break;
                }
            }
            {
                let ok = this_thread.remove_acquired_mutex(&this_mutex);
                debug_assert!(ok);
                #[cfg(debugging_scheduler)]
                crate::trace!(
                    "TH:0x{:x} has removed acquired mutex {:?}",
                    Thread::id(&this_thread),
                    self as *const _
                );
                let prio = Self::recover_priority(&this_thread, &this_mutex);
                #[cfg(debugging_scheduler)]
                crate::trace!(
                    "TH:0x{:x} has recover priority to {}",
                    Thread::id(&this_thread),
                    prio,
                );
            }
            self.replace_owner(None);
        }
        #[cfg(debugging_scheduler)]
        crate::trace!(
            "TH:0x{:x} has released mutex {:?}",
            Thread::id(&this_thread),
            self as *const _
        );
        drop(this_thread);
        scheduler::yield_me_now_or_later();
    }

    /// Force-release the mutex: clear its owner and nesting count, demote any
    /// priority the owner inherited through it (PI recovery), and wake all
    /// waiters so they re-contend. Called by robust exit
    /// (`Thread::release_all_mutexes`) when a thread retires while still
    /// holding mutexes; also usable as a general-purpose teardown.
    ///
    /// Ends with `yield_me_now_or_later()`, which is a no-op while preemption
    /// is disabled — so robust exit drains every acquired mutex before the
    /// retiring thread finally switches away.
    pub fn reset(&self) {
        let mut this_lock = self.pending.irqsave_lock();
        let owner = self.owner();
        self.nesting_count.set(0);
        if let Some(ref owner) = owner {
            // SAFETY: `mutex_node` is a value field of `self` whose intrusive
            // node points back to `self` (the live `Mutex` this `Arc` was
            // cloned from). We hold an exclusive borrow of the surrounding
            // Mutex's `pending` lock here, so no concurrent post/pend can
            // mutate `mutex_node` while we clone the `Arc`. The produced
            // `Arc` is a strong ref to `self`, keeping it alive for
            // `remove_acquired_mutex` / `recover_priority`.
            let this_mutex = unsafe { MutexList::clone_from(&self.mutex_node) };
            let _ok = owner.remove_acquired_mutex(&this_mutex);
            Self::recover_priority(owner, &this_mutex);
        }
        self.replace_owner(None);
        let _woken = wait_queue::wake_up_all(this_lock.deref_mut());
        drop(this_lock);
        scheduler::yield_me_now_or_later();
    }

    // Return this thread's previous priority.
    fn recover_priority(this_thread: &ThreadNode, this_mutex: &Arc<Self>) -> ThreadPriority {
        let old_prio = this_thread.priority();
        if !this_thread.has_acquired_mutex() {
            this_thread.lock().recover_priority();
            return old_prio;
        }
        let mut limit = 0;
        let mut prio = old_prio;
        for (limit, mutex) in this_thread.acquired_mutexes_mut().iter().enumerate() {
            if limit >= CHAIN_LENGTH_LIMIT {
                break;
            }
            debug_assert_ne!(mutex as *const _, Arc::as_ptr(this_mutex));
            #[cfg(debugging_scheduler)]
            crate::trace!(
                "Trying to get read lock of mutex {:?}, estimated R {}, W {}",
                mutex as *const _,
                mutex.pending.reader_count(),
                mutex.pending.writer_count(),
            );
            let read = mutex.pending.irqsave_read();
            #[cfg(debugging_scheduler)]
            crate::trace!("Got the read lock of mutex {:?}", mutex as *const _);
            let Some(front) = read.front() else {
                continue;
            };
            prio = core::cmp::min(prio, front.thread.priority());
        }
        let _ = this_thread.lock().promote_priority_to(prio);
        old_prio
    }
}

impl Default for Mutex {
    fn default() -> Self {
        Mutex::new()
    }
}

impl !Send for Mutex {}
unsafe impl Sync for Mutex {}

/// RAII guard for [`Mutex`]
#[must_use]
pub struct MutexGuard<'a, T> {
    mutex: &'a Mutex,
    data: &'a UnsafeCell<T>,
}

impl Mutex {
    /// Lock `self` and return a guard granting exclusive `&mut` access to the
    /// `UnsafeCell`-wrapped `data`. Sleeps (PI-aware) on contention; never
    /// times out (`Tick::MAX`). Must be called from process context
    /// (`pend_for` `debug_assert!(!irq::is_in_irq())`).
    pub fn lock_guard<'a, T>(&'a self, data: &'a UnsafeCell<T>) -> MutexGuard<'a, T> {
        let _ = self.pend_for(Tick::MAX);
        MutexGuard { mutex: self, data }
    }
}

impl<T> Deref for MutexGuard<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        // SAFETY: `self` holds the lock; exclusive access is guaranteed while
        // the guard is live.
        unsafe { &*self.data.get() }
    }
}

impl<T> DerefMut for MutexGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: same as deref; `&mut` is sound because the lock is held.
        unsafe { &mut *self.data.get() }
    }
}

impl<T> Drop for MutexGuard<'_, T> {
    fn drop(&mut self) {
        self.mutex.post();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        scheduler,
        sync::{atomic_wait, atomic_wake, wait_until, wake, ConstBarrier},
        thread, time,
    };
    use alloc::{boxed::Box, vec, vec::Vec};
    use blueos_test_macro::{only_test, test};
    use core::sync::atomic::{AtomicUsize, Ordering};

    const NO_WAITING: Tick = Tick(0);

    #[test]
    fn test_mutex_new() {
        // Test successful creation with valid counter
        let mutex = Mutex::new();
        assert_eq!(mutex.nesting_count(), 0);

        let mutex1 = Mutex::new();
        assert_eq!(mutex1.nesting_count(), 0);
    }

    #[test]
    fn test_mutex_init() {
        let mutex = Mutex::new();

        // Test initialization
        let result = mutex.init();
        assert!(result);

        // Test multiple initializations
        let result2 = mutex.init();
        assert!(!result2);
    }

    #[test]
    fn test_mutex_pend_post_success() {
        let mutex = Mutex::create();

        // Test successful pend
        let result = mutex.pend_for(Tick::MAX);
        assert!(result);
        assert_eq!(mutex.nesting_count(), 1);

        // post operations
        mutex.post();
        assert_eq!(mutex.nesting_count(), 0);

        // pend
        let result = mutex.pend_for(Tick::MAX);
        assert!(result);
        assert_eq!(mutex.nesting_count(), 1);

        // post operations
        mutex.post();
        assert_eq!(mutex.nesting_count(), 0);
    }

    #[test]
    fn test_mutex_multi_pend_success() {
        let mutex = Mutex::create();

        // Test successful pend
        let result = mutex.pend_for(Tick::MAX);
        assert!(result);
        assert_eq!(mutex.nesting_count(), 1);

        // pend operations
        assert!(mutex.pend_for(Tick::MAX));
        assert_eq!(mutex.nesting_count(), 2);
        mutex.post();
        mutex.post();
    }

    #[test]
    fn test_mutex_multi_pend_post_success() {
        let mutex = Mutex::create();

        // Test 10x pend operations
        for i in 0..10 {
            let result = mutex.pend_for(Tick(10));
            assert!(result);
            assert_eq!(mutex.nesting_count(), i + 1);
        }

        // test 10x post operations
        for i in 0..10 {
            assert_eq!(mutex.nesting_count(), 10 - i);
            mutex.post();
        }
        assert_eq!(mutex.nesting_count(), 0);

        // Test 10x pend operations again
        for i in 0..10 {
            let result = mutex.pend_for(Tick(10));
            assert!(result);
            assert_eq!(mutex.nesting_count(), i + 1);
        }

        // test 10x post operations
        for i in 0..10 {
            assert_eq!(mutex.nesting_count(), 10 - i);
            mutex.post();
        }
        assert_eq!(mutex.nesting_count(), 0);
    }

    #[test]
    fn test_mutex_multi_thread1() {
        let mutex = Mutex::create();

        let mutex_consumer = mutex.clone();
        let pend_flag = Arc::new(AtomicUsize::new(0));
        let pend_flag_clone = pend_flag.clone();

        let consumer = thread::spawn(move || {
            wait_until(1, &pend_flag_clone);
            assert_eq!(mutex_consumer.nesting_count(), 1);
            pend_flag_clone.store(2, Ordering::Relaxed);
            wake(&pend_flag_clone);
            mutex_consumer.pend_for(Tick(10));
            assert_eq!(mutex_consumer.nesting_count(), 1);
            mutex_consumer.post();
            pend_flag_clone.fetch_add(1, Ordering::SeqCst);
            wake(&pend_flag_clone);
        });
        mutex.pend_for(Tick(10));
        assert_eq!(mutex.nesting_count(), 1);
        pend_flag.store(1, Ordering::SeqCst);
        wake(&pend_flag);
        wait_until(2, &pend_flag);
        mutex.post();
        wait_until(3, &pend_flag);
    }

    #[test]
    fn test_mutex_multi_thread_nowaiting() {
        let mutex = Mutex::create();

        let mutex_consumer = mutex.clone();
        let pend_flag = Arc::new(AtomicU32::new(0));
        let pend_flag_clone = pend_flag.clone();

        let consumer = thread::spawn(move || {
            while pend_flag_clone.load(Ordering::SeqCst) == 0 {
                scheduler::yield_me();
            }

            assert_eq!(mutex_consumer.nesting_count(), 1);
            let result = mutex_consumer.pend_for(NO_WAITING);
            assert!(!result);
            pend_flag_clone.fetch_add(1, Ordering::SeqCst);
        });
        mutex.pend_for(Tick(10));
        assert_eq!(mutex.nesting_count(), 1);
        pend_flag.fetch_add(1, Ordering::SeqCst);
        while pend_flag.load(Ordering::SeqCst) == 1 {
            scheduler::yield_me();
        }
        mutex.post();
    }

    /// Test mutex timeout with multi-threading.
    ///
    /// This test verifies that:
    /// 1. A thread correctly times out when waiting for a mutex held by another thread
    /// 2. The timeout mechanism works correctly in a multi-threaded scenario
    ///
    /// Test logic:
    /// - Main thread acquires mutex and holds for ~10 ticks
    /// - Child thread tries to acquire mutex with 5 tick timeout (LESS than main holds)
    /// - Child thread should timeout (result = false)
    /// - This verifies the mutex timeout functionality works correctly
    #[test]
    fn test_mutex_multi_thread_timeout() {
        let mutex = Mutex::create();
        let pend_flag = Arc::new(AtomicUsize::new(0));
        let closure = {
            let pend_flag = pend_flag.clone();
            let mutex = mutex.clone();
            move || {
                wait_until(1, &pend_flag);
                assert_eq!(mutex.nesting_count(), 1);
                // Use 5 tick timeout - LESS than main thread's hold time (10 ticks)
                // This ensures we timeout before getting the mutex
                let result = mutex.pend_for(Tick(5));
                assert!(!result, "Expected timeout, but acquired mutex");
                pend_flag.fetch_add(1, Ordering::SeqCst);
                wake(&pend_flag);
            }
        };
        let consumer = thread::spawn(closure);
        let succ = mutex.pend_for(Tick(10));
        assert!(succ);
        assert_eq!(mutex.nesting_count(), 1);
        pend_flag.fetch_add(1, Ordering::SeqCst);
        wake(&pend_flag);
        // Hold mutex for ~10 ticks (longer than child's 5 tick timeout)
        let start = Tick::now();
        let mut current = start;
        while current.0 - start.0 < 10 {
            scheduler::relinquish_me();
            current = Tick::now();
        }
        // Wait for child to finish (timeout or acquire mutex)
        // Note: In QEMU virtualization, timing may be imprecise. We wait for the child
        // to complete its pend_for before releasing the mutex to avoid race conditions.
        wait_until(2, &pend_flag);
        mutex.post();
    }

    #[test]
    fn test_mutex_multi_thread_priority1() {
        let sync0 = Arc::new(ConstBarrier::<{ 2 }>::new());
        let consumer_sync0 = sync0.clone();
        let sync1 = Arc::new(ConstBarrier::<{ 2 }>::new());
        let consumer_sync1 = sync1.clone();
        let mutex = Mutex::create();
        let mutex_consumer = mutex.clone();
        let current = crate::scheduler::current_thread();
        let origin_priority = current.priority();
        let consumer = thread::spawn(move || {
            // We have to wait the outer thread to change this thread's priority.
            consumer_sync0.wait();
            let current = crate::scheduler::current_thread();
            assert_eq!(origin_priority - 1, current.priority());
            // We have to wait the outer thread to get the mutex first.
            consumer_sync1.wait();
            // Now the outer thread has got the mutex, the following pend_for
            // will promote the priority of the outer thread temporarily.
            let result = mutex_consumer.pend_for(Tick(10));
            assert!(result);
            mutex_consumer.post();
        });
        let current = crate::scheduler::current_thread();
        let thread = consumer.unwrap().clone();
        let mut w = thread.lock();
        w.set_priority(origin_priority - 1);
        drop(w);
        sync0.wait();
        mutex.pend_for(Tick(10));
        assert_eq!(mutex.nesting_count(), 1);
        sync1.wait();
        // Spin until consumer thread has suspended on the mutex.
        while mutex.pending.irqsave_lock().is_empty() {
            scheduler::yield_me();
            core::hint::spin_loop();
        }
        assert_eq!(origin_priority - 1, current.priority());
        mutex.post();
        assert_eq!(origin_priority, current.priority());
        assert_eq!(current.origin_priority(), current.priority());
    }

    // Demonstrate a classic PI scene. Event orders,
    // t1[P3] acquires mu0, success, until t0 is acquiring mu1.
    // t2[P6] acquires mu1, success.
    // t2[P6] acquires mu0, waiting for t1 to release.
    // t0[P0] acquires mu1, waiting for t2 to release.
    #[test]
    fn test_blocking_mutex_chain_basic() {
        // A clock to sync states between threads.
        let clock = Arc::new(AtomicUsize::new(0));
        let mut mu = vec![Mutex::create(), Mutex::create(), Mutex::create()];
        let t0 = {
            let clock = clock.clone();
            let mu = mu.clone();
            thread::Builder::new(thread::Entry::Closure(Box::new(move || {
                wait_until(2, &clock);
                let ok = mu[1].pend_for(Tick::MAX);
                assert!(ok);
                mu[1].post();
                clock.fetch_add(1, Ordering::Relaxed);
                wake(&clock);
            })))
            .set_priority(0 as ThreadPriority)
            .start()
        };
        let t2 = {
            let clock = clock.clone();
            let mu = mu.clone();
            thread::Builder::new(thread::Entry::Closure(Box::new(move || {
                let this_thread = scheduler::current_thread_ref();
                wait_until(1, &clock);
                let ok = mu[1].pend_for(Tick::MAX);
                assert!(ok);
                clock.fetch_add(1, Ordering::Relaxed);
                wake(&clock);
                let ok = mu[0].pend_for(Tick::MAX);
                assert_eq!(this_thread.priority(), 0);
                mu[0].post();
                assert_eq!(this_thread.priority(), 0);
                mu[1].post();
                assert_eq!(this_thread.priority(), this_thread.origin_priority());
            })))
            .set_priority(6 as ThreadPriority)
            .start()
        };
        let t1 = {
            let clock = clock.clone();
            let mu = mu.clone();
            let t0 = t0.clone();
            let t2 = t2.clone();
            thread::Builder::new(thread::Entry::Closure(Box::new(move || {
                let this_thread = scheduler::current_thread_ref();
                wait_until(0, &clock);
                let ok = mu[0].pend_for(Tick::MAX);
                assert!(ok);
                clock.fetch_add(1, Ordering::Relaxed);
                wake(&clock);
                // The wait edge is published before PI propagation. Inspect the
                // queues under their locks to wait for propagation and enqueueing
                // to finish before checking the inherited priority.
                for (mutex, waiter) in [(&mu[0], &t2), (&mu[1], &t0)] {
                    loop {
                        let queued = mutex
                            .pending
                            .irqsave_lock()
                            .iter()
                            .any(|entry| Arc::is(&entry.thread, waiter));
                        if queued {
                            break;
                        }
                        scheduler::yield_me();
                    }
                }
                // PI successfully performed.
                assert_eq!(this_thread.priority(), 0);
                mu[0].post();
                assert_eq!(this_thread.priority(), this_thread.origin_priority());
                assert_eq!(this_thread.priority(), 3);
            })))
            .set_priority(3 as ThreadPriority)
            .start()
        };
        wait_until(3, &clock);
    }

    #[test]
    fn test_acquire_many_mutexes() {
        use crate::config::MAX_THREAD_PRIORITY;
        #[cfg(target_pointer_width = "32")]
        const N: usize = blueos_kconfig::CONFIG_UNITTEST_THREAD_NUM as usize;
        #[cfg(target_pointer_width = "32")]
        const M: usize = N / 8;
        #[cfg(target_pointer_width = "64")]
        // FIXME: We still have performance issue under SMP mode. If number of
        // mutexes >= 64, it takes nearly one minute to finish.
        const N: usize = 256;
        #[cfg(target_pointer_width = "64")]
        const M: usize = N / 8;
        let counter = Arc::new(AtomicUsize::new(0));
        let mut mu = Arc::new(alloc::vec::Vec::new());
        for i in 0..M {
            unsafe { Arc::get_mut_unchecked(&mut mu) }.push(Mutex::create());
        }
        for i in 0..N {
            let prio = i % ((MAX_THREAD_PRIORITY + 1) as usize);
            let mu = mu.clone();
            let counter = counter.clone();
            let t = thread::Builder::new(thread::Entry::Closure(Box::new(move || {
                for m in mu.iter() {
                    m.pend_for(Tick::MAX);
                }
                for m in mu.iter().rev() {
                    m.post();
                }
                counter.fetch_add(1, Ordering::Relaxed);
                wake(&counter);
                let this_thread = scheduler::current_thread();
                assert_eq!(this_thread.origin_priority(), this_thread.priority());
            })))
            .set_priority(MAX_THREAD_PRIORITY - (prio as ThreadPriority))
            .start();
        }
        wait_until(N, &counter);
    }

    type MutexGroup = Vec<Arc<Mutex>>;

    #[inline]
    fn create_mutex_group(n: usize) -> Arc<MutexGroup> {
        let mut mg = Arc::new(Vec::new());
        for i in 0..n {
            unsafe { Arc::get_mut_unchecked(&mut mg) }.push(Mutex::create());
        }
        mg
    }

    #[inline]
    fn pend_mutex_group(mg: &Arc<MutexGroup>) {
        for m in mg.iter() {
            m.pend_for(Tick::MAX);
        }
    }

    #[inline]
    fn post_mutex_group(mg: &Arc<MutexGroup>) {
        for m in mg.iter().rev() {
            m.post()
        }
    }

    #[inline]
    fn pend_then_post_forked_mutex_groups(
        fst: &Arc<MutexGroup>,
        sec: &Arc<MutexGroup>,
        third: &Arc<MutexGroup>,
    ) {
        pend_mutex_group(fst);
        pend_mutex_group(sec);
        pend_mutex_group(third);
        post_mutex_group(third);
        post_mutex_group(sec);
        post_mutex_group(fst);
    }

    #[test]
    fn test_acquire_many_mutexes_1() {
        // This test aims to demonstrate our implementation doesn't make system
        // hang in a relatively complex scene.
        // Acquirement of mutex group shapes as follows
        // MG0   MG1
        // |_____|
        //    |
        //    MG2
        // ___|___
        // |     |
        // MG3   MG4
        // Thread group0 acquires MG0, MG2, MG3
        // Thread group1 acquires MG1, MG2, MG4
        use crate::config::MAX_THREAD_PRIORITY;
        #[cfg(target_pointer_width = "32")]
        const N: usize = (blueos_kconfig::CONFIG_UNITTEST_THREAD_NUM / 4) as usize;
        #[cfg(target_pointer_width = "32")]
        const M: usize = N / 4;
        #[cfg(target_pointer_width = "64")]
        // FIXME: We still have performance issue under SMP mode. If number of
        // mutexes >= 64, it takes nearly one minute to finish.
        const N: usize = 32;
        #[cfg(target_pointer_width = "64")]
        const M: usize = N / 4;
        let counter = Arc::new(AtomicUsize::new(0));
        let mg0 = create_mutex_group(M);
        let mg1 = create_mutex_group(M);
        let mg2 = create_mutex_group(M);
        let mg3 = create_mutex_group(M);
        let mg4 = create_mutex_group(M);
        // Create thread group0.
        for i in 0..N {
            let mg0 = mg0.clone();
            let mg2 = mg2.clone();
            let mg3 = mg3.clone();
            let counter = counter.clone();
            let prio = i % ((MAX_THREAD_PRIORITY + 1) as usize);
            thread::Builder::new(thread::Entry::Closure(Box::new(move || {
                pend_then_post_forked_mutex_groups(&mg0, &mg2, &mg3);
                counter.fetch_add(1, Ordering::Relaxed);
                wake(&counter);
                let this_thread = scheduler::current_thread();
                assert_eq!(this_thread.origin_priority(), this_thread.priority());
            })))
            .set_priority(MAX_THREAD_PRIORITY - (prio as ThreadPriority))
            .start();
        }
        // Create thread group1.
        for i in 0..N {
            let mg1 = mg0.clone();
            let mg2 = mg2.clone();
            let mg4 = mg3.clone();
            let counter = counter.clone();
            let prio = i % ((MAX_THREAD_PRIORITY + 1) as usize);
            thread::Builder::new(thread::Entry::Closure(Box::new(move || {
                pend_then_post_forked_mutex_groups(&mg1, &mg2, &mg4);
                counter.fetch_add(1, Ordering::Relaxed);
                wake(&counter);
                let this_thread = scheduler::current_thread();
                assert_eq!(this_thread.origin_priority(), this_thread.priority());
            })))
            .set_priority(MAX_THREAD_PRIORITY - (prio as ThreadPriority))
            .start();
        }
        wait_until(2 * N, &counter);
    }
}
