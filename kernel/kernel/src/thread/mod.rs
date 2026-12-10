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
#[cfg(event_flags)]
use crate::sync::event_flags::{EventFlags, EventFlagsMode};
use crate::{
    arch,
    arch::Context,
    config,
    config::DEFAULT_STACK_SIZE,
    debug, scheduler,
    support::{Region, RegionalObjectBuilder, Storage},
    sync::{
        mqueue::MessageQueue,
        mutex::{MutexList, MutexListIterator},
        semaphore::Semaphore,
        Mutex, SpinLockIrq, SpinLockIrqGuard,
    },
    thread::builder::GlobalQueue,
    time::Tick,
    types::{
        impl_simple_intrusive_adapter, Arc, ArcCas, AtomicUint, IlistHead, ThreadPriority, Uint,
        UniqueListHead,
    },
};
#[cfg(enable_process)]
use crate::{
    process::Process,
    types::{ArcList, GenericList},
};
use alloc::boxed::Box;
#[cfg(enable_process)]
use alloc::sync::Weak;
use core::{
    alloc::Layout,
    cell::Cell,
    ptr::NonNull,
    sync::atomic::{AtomicI32, AtomicU32, AtomicUsize, Ordering},
};

mod builder;
pub use builder::*;
mod deferred;
pub(crate) use deferred::post as post_deferred_cleanup;
pub use deferred::{CleanupError, DeferredCleanup};

pub type ThreadNode = Arc<Thread>;

/// What a thread is blocked on. A thread blocks on at most one object at a
/// time, so `pending_blocker` holds exactly one variant (or `None`). The
/// `Mutex` variant drives priority-inheritance (PI) chain walking; the others
/// (sema / event / mq) do not participate in PI and naturally break the chain.
///
/// Carries an `Arc` so `inner_detach` can re-lock the host's `WaitQueue` to
/// unlink the dying thread's `WaitEntry` *before* the thread is force-freed.
/// The `Arc` keeps the host alive across detach: a host's `delete()`/`reset()`
/// drops its `WaitQueue` lock before freeing the host, so a raw pointer would
/// race that free on another core.
#[derive(Debug)]
pub enum PendRef {
    Mutex(Arc<Mutex>),
    Sema(Arc<Semaphore>),
    #[cfg(event_flags)]
    Event(Arc<EventFlags>),
    /// `dir` is `0` for the sender queue (SEND_TYPE) and `1` for the receiver
    /// queue (RECV_TYPE), matching `sync::mqueue`.
    Mq {
        mq: Arc<MessageQueue>,
        dir: u8,
    },
}

pub enum Entry {
    C(extern "C" fn()),
    Posix(
        extern "C" fn(*mut core::ffi::c_void),
        *mut core::ffi::c_void,
    ),
    Closure(Box<dyn FnOnce()>),
    /// First entry of a user thread: resume at `pc` in EL0/U with `sp` as the
    /// user stack pointer. The owning process's address space is activated by
    /// the scheduler switch path; the forged `arch::Context` carries the
    /// privilege level. No kernel-side run wrapper is used.
    #[cfg(user_mode)]
    User {
        pc: usize,
        sp: usize,
    },
}

impl core::fmt::Debug for Entry {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        Ok(())
    }
}

/// Select whether retirement executes a callback inline or posts it to a worker.
#[derive(Debug)]
#[must_use = "retain the callback until retirement or explicitly execute it"]
pub enum Cleanup {
    Inline(Entry),
    Deferred(DeferredCleanup),
}

#[derive(Debug, Copy, Clone, Default, PartialEq, Eq)]
pub enum ThreadKind {
    AsyncPoller,
    Idle,
    #[default]
    Normal,
    #[cfg(soft_timer)]
    SoftTimer,
    /// Runs in its owning process's address space at user privilege (EL0/U).
    /// The switch path activates the address space and the forged context
    /// returns to user mode via the shared trap-return path.
    #[cfg(user_mode)]
    User,
}

#[derive(Debug)]
#[must_use = "retain the stack until its execution and payload accesses finish"]
pub struct Stack {
    storage: Storage,
    usable_len: usize,
}

impl Stack {
    /// End of the execution stack. Reserved startup data may follow it in
    /// the same allocation and remains owned by this stack.
    #[inline]
    pub fn top(&self) -> *mut u8 {
        unsafe { self.storage.base().add(self.size()) }
    }

    #[inline]
    pub fn base(&self) -> *mut u8 {
        self.storage.base()
    }

    #[inline]
    pub fn from_size(size: usize) -> Option<Self> {
        let layout = Layout::from_size_align(size, core::mem::align_of::<Context>()).ok()?;
        let storage = Storage::from_layout(layout);
        // Storage::from_layout does not check for allocation failure (it returns
        // a Storage holding a null base). Detect that here so callers can fail
        // gracefully via Option instead of silently creating a thread with a
        // null stack, which would crash/hang the scheduler with no diagnostics.
        if storage.base().is_null() {
            return None;
        }
        Some(Self {
            storage,
            usable_len: size,
        })
    }

    pub const fn new() -> Self {
        Self {
            storage: Storage::new(),
            usable_len: 0,
        }
    }

    #[inline]
    pub fn from_raw(base: *mut u8, size: usize) -> Option<Self> {
        const ALIGN: usize = core::mem::align_of::<Context>();
        if size < ALIGN {
            return None;
        }
        if base.is_null() {
            return None;
        }
        if !(base as usize).is_multiple_of(ALIGN) {
            return None;
        }
        Some(Self {
            storage: unsafe { Storage::from_raw(base, size) },
            usable_len: size,
        })
    }

    /// Execution-stack length, excluding any reserved startup payload.
    pub fn size(&self) -> usize {
        self.usable_len
    }

    /// Reserve a payload above the execution stack, retaining the original
    /// allocation and deallocation layout. Thread::init uses the reduced top,
    /// so its context and bootstrap frames cannot overwrite the payload.
    pub(crate) fn reserve_top(&mut self, bytes: usize) -> Option<*mut u8> {
        let len = self.usable_len.checked_sub(bytes)?;
        if len < core::mem::size_of::<Context>() + core::mem::align_of::<Context>()
            || !(self.base().addr() + len).is_multiple_of(core::mem::align_of::<Context>())
        {
            return None;
        }
        self.usable_len = len;
        Some(self.top())
    }
}

impl_simple_intrusive_adapter!(OffsetOfSchedNode, Thread, sched_node);
impl_simple_intrusive_adapter!(OffsetOfGlobal, Thread, global);
#[cfg(enable_process)]
impl_simple_intrusive_adapter!(OffsetOfProcessNode, Thread, process_node);

// Intrusive list of the threads owned by a process.
#[cfg(enable_process)]
pub(crate) type ThreadList = ArcList<Thread, OffsetOfProcessNode>;
#[cfg(enable_process)]
pub(crate) type ThreadListNode = <ThreadList as GenericList>::Node;

// When a thread is created or is removed from the RQ.
pub const IDLE: Uint = 0;
// When a thread is added to a RQ.
pub const READY: Uint = 1;
// When a thread is running.
pub const RUNNING: Uint = 2;
// When a thread is suspended.
pub const SUSPENDED: Uint = 3;
// When a thread is retired.
pub const RETIRED: Uint = 4;

#[derive(Clone, Copy, Debug, Default)]
pub struct ThreadStats {
    start: u64,
    cycles: u64,
}

impl ThreadStats {
    pub const fn new() -> Self {
        Self {
            start: 0,
            cycles: 0,
        }
    }

    pub fn increment_cycles(&mut self, cycles: u64) {
        let cur = self.get_cycles();
        self.cycles = cur + cycles.saturating_sub(self.start);
    }

    pub fn set_start_cycles(&mut self, start: u64) {
        self.start = start;
    }

    pub fn start_cycles(&self) -> u64 {
        self.start
    }

    pub fn get_cycles(&self) -> u64 {
        self.cycles
    }
}

pub(crate) type GlobalQueueListHead = UniqueListHead<Thread, OffsetOfGlobal, GlobalQueue>;

#[derive(Default)]
pub(crate) struct SignalContext {
    pending_signals: u32,
    active: bool,
    handling: bool,
    // Will recover thread_context at recover_sp on exiting of signal handler.
    recover_sp: usize,
    thread_context: arch::Context,
    once_action: [Option<Box<dyn FnOnce()>>; 32],
}

impl core::fmt::Debug for SignalContext {
    fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        Ok(())
    }
}

#[derive(Debug)]
pub struct Thread {
    global: GlobalQueueListHead,
    sched_node: IlistHead<Thread, OffsetOfSchedNode>,
    kind: ThreadKind,
    // Thread owns Stack::Alloc. It calls dealloc when dropping its self.
    stack: Stack,
    // If saved_sp is 0, the thread should be in RUNNING state. Otherwise, it's
    // switching context or is in a non RUNNING state.
    saved_sp: AtomicUsize,
    // This value may change at runtime. Atomic so a priority boost (PR-B
    // PI) is visible to another core without taking Thread.lock().
    priority: AtomicU32,
    state: AtomicUint,
    // The high bit records a signal delivery request. The remaining bits
    // count preemption guards, including a suspended scheduler operation.
    preempt_count: AtomicUint,
    inner: SpinLockIrq<ThreadInner>,
    // The sync object this thread is blocked on (Mutex / Sema / Event / Mq).
    // Drives priority-inheritance chain walking for the Mutex variant.
    pending_blocker: ArcCas<PendRef>,
    // Mutexes this thread has acquired.  It's protected by its own spinlock to
    // avoid deadlock, since before this change we might have lock pattern
    // Thread0:
    // - Lock mutex's spinlock
    // - Lock this thread
    // - Change priority
    // Thread1:
    // - Lock this thread
    // - Iterate over acquired mutexes
    // - Lock mutex's spinlock
    // - Check mutex's pending queue
    acquired_mutexes: SpinLockIrq<MutexList>,
    // Intrusive node linking this thread into its owning process's thread
    // list. Protected by the process's `threads` spinlock.
    #[cfg(enable_process)]
    process_node: ThreadListNode,
    // Error code injected by a sync object's reset()/delete() so a blocked
    // waiter bails out instead of touching freed memory. 0 = normal wake.
    wait_error: AtomicI32,
    #[cfg(round_robin)]
    rr: RoundRobin,
}

#[derive(Debug)]
struct ThreadInner {
    // Cleanup function will be invoked when retiring.
    cleanup: Option<Cleanup>,
    // This is the static priority of this thread.
    origin_priority: ThreadPriority,
    #[cfg(thread_stats)]
    stats: ThreadStats,
    #[cfg(event_flags)]
    event_flags_mode: EventFlagsMode,
    #[cfg(event_flags)]
    event_flags_mask: u32,
    // An opaque pointer used by C extensions. Must be noted, these C extensions
    // are aware of kernel's APIs, while POSIX are not. So librs' POSIX
    // implementation should not rely on this field.
    alien_ptr: Option<NonNull<core::ffi::c_void>>,
    signal_context: Option<Box<SignalContext>>,
    // A weak reference to the process this thread belongs to. Kernel/system
    // threads that are not owned by any process carry a dangling `Weak`
    // (constructed via `Weak::new()`, whose `upgrade()` returns `None`).
    #[cfg(enable_process)]
    process: Weak<Process>,
}

/// Serializes compound thread updates with local kernel IRQs masked.
#[must_use]
pub struct ThreadGuard<'a> {
    thread: &'a Thread,
    inner: SpinLockIrqGuard<'a, ThreadInner>,
}

#[cfg(round_robin)]
#[derive(Default, Debug)]
pub(crate) struct RoundRobin {
    this_round_start_at: Cell<Tick>,
    time_slices: Cell<Tick>,
}

#[cfg(round_robin)]
impl RoundRobin {
    pub const fn new() -> Self {
        Self {
            this_round_start_at: Cell::new(Tick(0)),
            time_slices: Cell::new(Tick(0)),
        }
    }
}

extern "C" fn run_simple_c(f: extern "C" fn()) {
    f();
    scheduler::retire_me();
}

extern "C" fn run_posix(f: extern "C" fn(*mut core::ffi::c_void), arg: *mut core::ffi::c_void) {
    f(arg);
    scheduler::retire_me();
}

// FIXME: If the closure doesn't get run, memory leaks.
extern "C" fn run_closure(raw: *mut Box<dyn FnOnce()>) {
    // FIXME: If `retire_me` is called in the closure, we are unable to recycle
    // the Box and memory leaks.
    unsafe { Box::from_raw(raw)() };
    scheduler::retire_me();
}

impl Thread {
    const SIGNAL_PENDING: Uint = 1 << (Uint::BITS - 1);
    const PREEMPT_COUNT_MASK: Uint = Self::SIGNAL_PENDING - 1;

    #[cfg(thread_stats)]
    #[inline]
    pub fn stats(&self) -> ThreadStats {
        self.inner.lock().stats
    }

    #[inline]
    pub fn lock(&self) -> ThreadGuard<'_> {
        ThreadGuard {
            thread: self,
            inner: self.inner.lock(),
        }
    }

    #[inline(always)]
    pub fn stack_usage(&self) -> usize {
        let sp = arch::current_sp();
        self.stack.top() as usize - sp
    }

    #[inline(always)]
    pub fn validate_sp(&self) -> bool {
        let sp = arch::current_sp();
        sp >= self.stack.base() as usize && sp <= self.stack.top() as usize
    }

    #[inline(always)]
    pub fn saved_stack_usage(&self) -> usize {
        self.stack.top() as usize - self.saved_sp()
    }

    #[inline]
    pub fn stack_base(&self) -> usize {
        self.stack.base() as usize
    }

    #[inline]
    pub fn stack_size(&self) -> usize {
        self.stack.size()
    }

    #[inline]
    pub fn state(&self) -> Uint {
        self.state.load(Ordering::Relaxed)
    }

    // Set from the waker side. Release pairs with take_wait_error's AcqRel.
    // `err != 0` guard keeps a normal wake a no-op.
    #[inline]
    pub fn set_wait_error(&self, err: i32) {
        if err != 0 {
            self.wait_error.store(err, Ordering::Release);
        }
    }

    // One-shot drain on the waiter side: swap(0) so a normal wake yields 0,
    // an object-destroyed wake yields the injected code. AcqRel pairs with
    // set_wait_error's Release.
    #[inline]
    pub fn take_wait_error(&self) -> i32 {
        self.wait_error.swap(0, Ordering::AcqRel)
    }

    #[inline]
    pub fn state_to_str(&self) -> &str {
        let state = self.state.load(Ordering::Relaxed);
        match state {
            IDLE => "idle",
            READY => "ready",
            RUNNING => "running",
            SUSPENDED => "suspended",
            RETIRED => "retired",
            _ => "unknown",
        }
    }

    #[inline]
    pub fn kind(&self) -> ThreadKind {
        self.kind
    }

    #[inline]
    pub fn kind_to_str(&self) -> &str {
        match self.kind {
            ThreadKind::AsyncPoller => "async_poller",
            ThreadKind::Idle => "idle",
            ThreadKind::Normal => "normal",
            #[cfg(soft_timer)]
            ThreadKind::SoftTimer => "soft_timer",
            #[cfg(user_mode)]
            ThreadKind::User => "user",
        }
    }

    #[inline]
    pub fn transfer_state(&self, from: Uint, to: Uint) -> Result<(), Uint> {
        self.state
            .compare_exchange(from, to, Ordering::AcqRel, Ordering::Acquire)
            .map(|_| ())
    }

    #[inline]
    pub unsafe fn set_state(&self, to: Uint) -> &Self {
        self.state.store(to, Ordering::Relaxed);
        self
    }

    #[inline]
    pub fn set_kind(&mut self, kind: ThreadKind) -> &mut Self {
        self.kind = kind;
        self
    }

    #[inline]
    pub fn saved_sp(&self) -> usize {
        self.saved_sp.load(Ordering::Acquire)
    }

    #[inline]
    pub fn set_stack(&mut self, stack: Stack) -> &mut Self {
        self.stack = stack;
        self
    }

    #[inline]
    pub fn add_acquired_mutex(&self, mu: Arc<Mutex>) -> bool {
        self.acquired_mutexes.lock().push_back(mu)
    }

    #[inline]
    pub fn remove_acquired_mutex(&self, mu: &Arc<Mutex>) -> bool {
        self.acquired_mutexes
            .lock()
            .remove_if(|e| core::ptr::eq(Arc::as_ptr(mu), e))
            .is_some()
    }

    #[inline]
    pub fn has_acquired_mutex(&self) -> bool {
        !self.acquired_mutexes.lock().is_empty()
    }

    #[inline]
    pub fn acquired_mutexes_mut(&self) -> SpinLockIrqGuard<'_, MutexList> {
        self.acquired_mutexes.lock()
    }

    #[inline]
    pub fn replace_pending_blocker(&self, p: Option<Arc<PendRef>>) -> Option<Arc<PendRef>> {
        self.pending_blocker.swap(p, Ordering::Release)
    }

    /// Pop and reset every mutex this thread has acquired. Called by
    /// `retire_me` while the retiring thread is off the ready queues and
    /// cannot be stolen, so `pop_front` needs no extra synchronization.
    /// `reset()` wakes the mutex's waiters with ERESET and demotes any
    /// priority they inherited through this thread (PI recovery).
    pub fn release_all_mutexes(th: &ThreadNode) {
        loop {
            let m = th.acquired_mutexes_mut().pop_front();
            let Some(m) = m else {
                break;
            };
            m.reset();
        }
    }

    /// A thread blocks on at most one object at a time, so the first match is
    /// the only one and we `break` immediately. Called by
    /// `release_pending_blocker` while the host's `WaitQueue` lock is held,
    /// so the detach itself needs no extra synchronization.
    fn detach_wait_entry(q: &mut crate::scheduler::WaitQueue, th: &ThreadNode) {
        for entry in q.iter_mut() {
            if Arc::is(&entry.thread, th) {
                IlistHead::detach(&mut entry.wait_node);
                break;
            }
        }
    }

    /// Detach `th` from whatever sync object it is currently blocked on.
    /// Each variant re-locks the host's `WaitQueue`, unlinks the entry, then
    /// clears the `pending_blocker` field. The `Mutex` variant does not
    /// drive a priority-inheritance demote here — that is `reset()`'s job in
    /// `release_all_mutexes`; this function only removes the waiter from the
    /// queue so the dying thread can be freed without leaving a dangling
    /// `WaitEntry` in a live host's queue.
    pub fn release_pending_blocker(th: &ThreadNode) {
        if let Some(p) = th.pending_blocker() {
            match &*p {
                PendRef::Mutex(m) => Self::detach_wait_entry(&mut m.waitqueue_guard(), th),
                PendRef::Sema(s) => Self::detach_wait_entry(&mut s.wait_queue(), th),
                #[cfg(event_flags)]
                PendRef::Event(e) => Self::detach_wait_entry(&mut e.wait_queue(), th),
                PendRef::Mq { mq, dir } => {
                    Self::detach_wait_entry(&mut mq.pend_queue_of(*dir as usize), th)
                }
            }
            let _old = th.replace_pending_blocker(None);
        }
    }

    #[cfg(enable_process)]
    pub fn process(&self) -> Option<alloc::sync::Arc<Process>> {
        // SAFETY: cloning Weak<Process> only increments its weak count. The
        // owned snapshot remains valid if another CPU detaches the thread.
        let process = unsafe { self.inner.with_irqsave(|inner| inner.process.clone()) };
        process.upgrade()
    }

    const fn new(kind: ThreadKind, stack: Stack) -> Self {
        Self {
            stack,
            state: AtomicUint::new(IDLE),
            inner: SpinLockIrq::new(ThreadInner {
                cleanup: None,
                origin_priority: 0,
                #[cfg(thread_stats)]
                stats: ThreadStats::new(),
                #[cfg(event_flags)]
                event_flags_mode: EventFlagsMode::empty(),
                #[cfg(event_flags)]
                event_flags_mask: 0,
                alien_ptr: None,
                signal_context: None,
                #[cfg(enable_process)]
                process: Weak::new(),
            }),
            sched_node: IlistHead::<Thread, OffsetOfSchedNode>::new(),
            global: UniqueListHead::new(),
            saved_sp: AtomicUsize::new(0),
            priority: AtomicU32::new(0),
            preempt_count: AtomicUint::new(0),
            kind,
            pending_blocker: ArcCas::new(None),
            acquired_mutexes: SpinLockIrq::new(MutexList::new()),
            #[cfg(enable_process)]
            process_node: ThreadListNode::new(),
            wait_error: AtomicI32::new(0),
            #[cfg(round_robin)]
            rr: RoundRobin::new(),
        }
    }

    #[inline]
    pub fn id(me: &Self) -> usize {
        me as *const Self as usize
    }

    /// Defer involuntary preemption of the calling thread while `f` runs.
    /// Interrupts remain in their current state. To stay on this CPU, the
    /// closure must also avoid blocking or explicitly yielding.
    #[inline]
    pub fn with_preemption_disabled<R>(f: impl FnOnce() -> R) -> R {
        let _guard = Self::try_preempt_me();
        f()
    }

    #[inline]
    pub(crate) fn try_preempt_me() -> PreemptGuard {
        let current = scheduler::current_thread();
        let status = current.disable_preempt();
        PreemptGuard { t: current, status }
    }

    #[inline]
    pub(crate) fn try_preempt(t: &ThreadNode) -> PreemptGuard {
        PreemptGuard {
            t: t.clone(),
            status: t.disable_preempt(),
        }
    }

    #[inline]
    pub fn is_preemptable(&self) -> bool {
        self.preempt_count.load(Ordering::Relaxed) & Self::PREEMPT_COUNT_MASK == 0
    }

    #[inline]
    pub(crate) fn clear_saved_sp(&self) -> &Self {
        self.set_saved_sp(0);
        self
    }

    #[inline]
    pub(crate) fn reset_saved_sp(&self) -> &Self {
        self.set_saved_sp(self.stack.top() as usize);
        self
    }

    #[inline]
    pub(crate) fn set_saved_sp(&self, sp: usize) -> &Self {
        self.saved_sp.store(sp, Ordering::Release);
        self
    }

    #[inline]
    pub(crate) fn pending_blocker(&self) -> Option<Arc<PendRef>> {
        self.pending_blocker.load(Ordering::Acquire)
    }

    #[inline]
    pub fn priority(&self) -> ThreadPriority {
        self.priority.load(Ordering::Acquire)
    }

    #[inline]
    pub fn disable_preempt(&self) -> bool {
        let previous = self.preempt_count.fetch_add(1, Ordering::Release);
        debug_assert_ne!(
            previous & Self::PREEMPT_COUNT_MASK,
            Self::PREEMPT_COUNT_MASK
        );
        previous & Self::PREEMPT_COUNT_MASK == 0
    }

    #[inline]
    pub fn enable_preempt(&self) -> bool {
        let prev = self.preempt_count.fetch_sub(1, Ordering::Release);
        debug_assert_ne!(
            prev & Self::PREEMPT_COUNT_MASK,
            0,
            "enable_preempt underflow: preempt_count was 0 before decrement"
        );
        prev & Self::PREEMPT_COUNT_MASK == 1
    }

    /// Complete a scheduler operation in the resumed thread. A sender marks
    /// the existing counter, so the usual decrement also tells us whether
    /// delivery is needed, without a separate load or thread lock on yield.
    #[inline]
    pub(crate) fn finish_resumption(&self) {
        let previous = self.preempt_count.fetch_sub(1, Ordering::Release);
        debug_assert_ne!(previous & Self::PREEMPT_COUNT_MASK, 0);
        if core::intrinsics::unlikely(previous == (Self::SIGNAL_PENDING | 1)) {
            crate::signal::handle_signals();
        }
    }

    #[inline]
    pub fn preempt_count(&self) -> Uint {
        self.preempt_count.load(Ordering::Acquire) & Self::PREEMPT_COUNT_MASK
    }

    pub unsafe fn set_preempt_count(&self, val: Uint) -> &Self {
        debug_assert_eq!(val & Self::SIGNAL_PENDING, 0);
        self.preempt_count
            .fetch_update(Ordering::Release, Ordering::Relaxed, |old| {
                Some((old & Self::SIGNAL_PENDING) | val)
            })
            .unwrap();
        self
    }

    #[cfg(thread_stats)]
    #[inline]
    pub fn start_cycles(&self) -> u64 {
        self.stats().start_cycles()
    }

    #[cfg(thread_stats)]
    #[inline]
    pub fn get_cycles(&self) -> u64 {
        self.stats().get_cycles()
    }

    #[cfg(event_flags)]
    #[inline]
    pub fn event_flags_mode(&self) -> EventFlagsMode {
        self.lock().event_flags_mode()
    }

    #[cfg(event_flags)]
    #[inline]
    pub fn event_flags_mask(&self) -> u32 {
        self.lock().event_flags_mask()
    }

    #[inline]
    pub fn get_alien_ptr(&self) -> Option<NonNull<core::ffi::c_void>> {
        self.lock().get_alien_ptr()
    }

    #[inline]
    pub fn origin_priority(&self) -> ThreadPriority {
        self.lock().origin_priority()
    }

    #[cfg(round_robin)]
    pub fn this_round_start_at(&self) -> Tick {
        self.rr.this_round_start_at.get()
    }

    #[cfg(round_robin)]
    pub fn set_this_round_start_at(&self, moment: Tick) -> &Self {
        self.rr.this_round_start_at.set(moment);
        self
    }

    #[cfg(round_robin)]
    pub fn remaining_time_slices(&self) -> Tick {
        self.rr.time_slices.get()
    }

    #[cfg(round_robin)]
    pub fn elapse_time_slices(&self, elapsed: Tick) -> Tick {
        let old = self.rr.time_slices.get();
        let diff = if elapsed.0 >= old.0 {
            Tick(0)
        } else {
            Tick(old.0 - elapsed.0)
        };
        self.rr.time_slices.set(diff);
        diff
    }

    #[cfg(round_robin)]
    pub fn refresh_time_slices(&self) -> Tick {
        let mut current = self.rr.time_slices.get();
        if current.0 != 0 {
            return current;
        }
        current = Tick(blueos_kconfig::CONFIG_ROBIN_SLICE as usize);
        self.rr.time_slices.set(current);
        current
    }
}

impl ThreadGuard<'_> {
    #[inline]
    pub fn set_priority(&mut self, p: ThreadPriority) -> &mut Self {
        self.thread.priority.store(p, Ordering::Release);
        self
    }

    #[inline]
    pub fn take_cleanup(&mut self) -> Option<Cleanup> {
        self.inner.cleanup.take()
    }

    #[inline]
    pub fn set_cleanup(&mut self, cleanup: Entry) {
        self.inner.cleanup = Some(Cleanup::Inline(cleanup));
    }

    /// Install a prepared callback for ordinary worker execution at retirement.
    /// Prepare it with DeferredCleanup::new outside this thread's lock. The
    /// worker does not inherit this thread's Process or fd table.
    pub fn set_deferred_cleanup(&mut self, cleanup: DeferredCleanup) {
        self.inner.cleanup = Some(Cleanup::Deferred(cleanup));
    }

    /// Set the owning process. Called by `Process::add_thread`/
    /// `Process::remove_thread` while holding the thread's spinlock.
    #[cfg(enable_process)]
    pub fn set_process(&mut self, process: Weak<Process>) {
        self.inner.process = process;
    }

    #[inline]
    fn get_or_create_signal_context(&mut self) -> &mut SignalContext {
        self.inner.signal_context.get_or_insert_with(Box::default)
    }

    pub fn kill_with_once_handler(&mut self, signum: i32, f: impl FnOnce() + 'static) -> bool {
        if !self.kill(signum) {
            return false;
        }
        self.register_once_signal_handler(signum, f);
        true
    }

    pub fn kill(&mut self, signum: i32) -> bool {
        let sig_ctx = self.get_or_create_signal_context();
        let old = sig_ctx.pending_signals;
        sig_ctx.pending_signals |= 1 << signum;
        self.thread
            .preempt_count
            .fetch_or(Thread::SIGNAL_PENDING, Ordering::Release);
        // Return false if there is signum pending.
        (old & 1 << signum) == 0
    }

    pub fn register_once_signal_handler(&mut self, signum: i32, f: impl FnOnce() + 'static) {
        let sig_ctx = self.get_or_create_signal_context();
        sig_ctx.once_action[signum as usize] = Some(Box::new(f));
    }

    pub fn take_signal_handler(&mut self, signum: i32) -> Option<Box<dyn FnOnce()>> {
        let sig_ctx = self.get_or_create_signal_context();
        sig_ctx.once_action[signum as usize].take()
    }

    pub(crate) fn activate_signal_context(&mut self) -> bool {
        let saved_sp = self.thread.saved_sp();
        let sig_ctx = self.get_or_create_signal_context();
        // Nested signal handling is not supported.
        if sig_ctx.active {
            return false;
        }
        // Save the context being restored first.
        sig_ctx.recover_sp = saved_sp;
        let ctx = saved_sp as *const arch::Context;
        unsafe { core::ptr::copy(ctx, &mut sig_ctx.thread_context as *mut _, 1) };
        sig_ctx.active = true;
        true
    }

    fn is_in_signal_context(&self) -> bool {
        let Some(ref ctx) = self.inner.signal_context else {
            return false;
        };
        ctx.active
    }

    pub(crate) fn deactivate_signal_context(&mut self) {
        let sig_ctx = self.get_or_create_signal_context();
        debug_assert!(sig_ctx.active);
        let saved_sp = sig_ctx.recover_sp;
        let ctx = saved_sp as *mut arch::Context;
        unsafe { core::ptr::copy(&sig_ctx.thread_context as *const _, ctx, 1) };
        sig_ctx.active = false;
        self.thread.set_saved_sp(saved_sp);
    }

    pub(crate) fn signal_handler_sp(&mut self) -> usize {
        let saved_sp = self.thread.saved_sp();
        debug_assert_eq!(saved_sp % core::mem::align_of::<Context>(), 0);
        saved_sp - core::mem::size_of::<Context>()
    }

    /// High address
    /// ------------------------------ <--- stack.top() (below any reserved payload)
    /// | optional align gap (0..A)  |
    /// ------------------------------
    /// | Context for current thread |
    /// ------------------------------ <--- saved_sp (initial SP)
    /// |       stack region         |     (stack grows down)
    /// |           ...              |
    /// ------------------------------ <--- guard upper bound (if enabled)
    /// | stack guard region         |     (optional, usually no-access)
    /// ------------------------------ <--- stack.base()
    /// Low address
    /// FIXME: If an exception happens when SP is very close to (or already inside)
    /// the guard, hardware exception stacking (cortex-m) may touch this no-access region
    /// and trigger MemManage (for example DACCVIOL/MSTKERR); if fault handling
    /// cannot proceed, the fault may escalate to HardFault.
    pub(crate) fn init(&mut self, entry: Entry) -> &mut Self {
        unsafe { self.thread.set_state(IDLE) };
        // TODO: Stack sanity check.
        let maybe_sp = self.thread.stack.top() as usize
            - (core::mem::size_of::<arch::Context>() + core::mem::align_of::<arch::Context>());
        self.thread.acquired_mutexes.lock().init();

        let region = Region {
            base: maybe_sp,
            size: core::mem::size_of::<arch::Context>() + core::mem::align_of::<arch::Context>(),
        };
        let mut builder = RegionalObjectBuilder::new(region);
        let ctx = unsafe { builder.zeroed_after_start::<arch::Context>().unwrap() };

        // TODO: We should provide the thread a more rusty environment
        // to run the function safely.
        match entry {
            #[cfg(user_mode)]
            Entry::User { pc, sp } => {
                // Forge a first-entry user context: spsr=EL0t, elr=pc,
                // sp_el0=sp. The shared trap-return path (`eret`) drops to
                // EL0 at `pc`; no kernel run wrapper is used. The pc/sp live
                // only in this forged `arch::Context` frame on the kernel
                // stack — they are the authority the switch path and trap
                // return read (`saved_sp` as *mut Context), so the thread need
                // not carry a separate copy.
                ctx.init_user(pc, sp);
            }
            Entry::C(f) => {
                ctx.init();
                ctx.set_return_address(run_simple_c as *const () as usize)
                    .set_arg(0, unsafe { f as usize });
            }
            Entry::Closure(boxed) => {
                ctx.init();
                // FIXME: We need to make a new box to contain Box<dyn
                // FnOnce() + Send + 'static>, since *mut (dyn
                // FnOnce() + Send + 'static) is 64 bits in 32-bit
                // platform, aka, it's a fat pointer.
                let raw = Box::into_raw(Box::new(boxed));
                ctx.set_return_address(run_closure as *const () as usize)
                    .set_arg(0, raw as *mut Box<dyn FnOnce()> as usize);
            }
            Entry::Posix(f, arg) => {
                ctx.init();
                ctx.set_return_address(run_posix as *const () as usize)
                    .set_arg(0, unsafe { f as usize })
                    .set_arg(1, unsafe { arg as usize });
            }
        };
        // Set saved_sp ONLY AFTER ctx is fully initialized (mepc, gp, args).
        // Otherwise, on SMP another hart's spin_until_ready_to_run() could
        // observe saved_sp != 0 but mepc = 0, then context-switch into a
        // jump to 0x0.
        self.thread.set_saved_sp(ctx as *const _ as usize);
        self
    }

    #[cfg(thread_stats)]
    #[inline]
    pub fn increment_cycles(&mut self, cycles: u64) {
        self.inner.stats.increment_cycles(cycles);
    }

    #[cfg(thread_stats)]
    #[inline]
    pub fn set_start_cycles(&mut self, cycles: u64) {
        self.inner.stats.set_start_cycles(cycles);
    }

    #[cfg(event_flags)]
    #[inline]
    pub fn set_event_flags_mode(&mut self, mode: EventFlagsMode) {
        self.inner.event_flags_mode = mode;
    }

    #[cfg(event_flags)]
    #[inline]
    pub fn set_event_flags_mask(&mut self, mask: u32) {
        self.inner.event_flags_mask = mask;
    }

    #[inline]
    pub fn set_alien_ptr(&mut self, ptr: NonNull<core::ffi::c_void>) {
        self.inner.alien_ptr = Some(ptr);
    }

    #[inline]
    pub fn reset_alien_ptr(&mut self) -> &mut Self {
        self.inner.alien_ptr = None;
        self
    }

    #[inline]
    pub fn set_origin_priority(&mut self, p: ThreadPriority) -> &mut Self {
        self.inner.origin_priority = p;
        self
    }

    #[inline]
    pub fn pending_signals(&mut self) -> u32 {
        self.inner
            .signal_context
            .as_ref()
            .map_or_else(|| 0, |c| c.pending_signals)
    }

    #[inline]
    pub fn has_pending_signals(&mut self) -> bool {
        self.pending_signals() != 0
    }

    #[inline]
    pub fn clear_signal(&mut self, signum: i32) -> &Self {
        let Some(c) = &mut self.inner.signal_context else {
            return self;
        };
        c.pending_signals &= !(1 << signum);
        if c.pending_signals == 0 {
            self.thread
                .preempt_count
                .fetch_and(Thread::PREEMPT_COUNT_MASK, Ordering::Release);
        }
        self
    }

    #[inline]
    pub fn clear_all_signals(&mut self) -> &Self {
        let Some(c) = &mut self.inner.signal_context else {
            return self;
        };
        c.pending_signals = 0;
        self.thread
            .preempt_count
            .fetch_and(Thread::PREEMPT_COUNT_MASK, Ordering::Release);
        self
    }

    pub(crate) fn begin_signal_handling(&mut self) -> bool {
        let ctx = self.get_or_create_signal_context();
        if ctx.handling || ctx.pending_signals == 0 {
            return false;
        }
        ctx.handling = true;
        true
    }

    pub(crate) fn finish_signal_handling(&mut self) -> bool {
        let ctx = self.get_or_create_signal_context();
        if ctx.pending_signals != 0 {
            return false;
        }
        ctx.handling = false;
        true
    }

    #[inline]
    pub fn recover_priority(&mut self) -> &mut Self {
        self.thread
            .priority
            .store(self.inner.origin_priority, Ordering::Release);
        self
    }

    #[inline]
    pub fn promote_priority_to(&mut self, target_priority: ThreadPriority) -> bool {
        if target_priority >= self.thread.priority.load(Ordering::Relaxed) {
            return false;
        }
        self.thread
            .priority
            .store(target_priority, Ordering::Release);
        true
    }

    #[inline]
    pub fn get_alien_ptr(&self) -> Option<NonNull<core::ffi::c_void>> {
        self.inner.alien_ptr
    }

    #[inline]
    pub fn origin_priority(&self) -> ThreadPriority {
        self.inner.origin_priority
    }

    #[cfg(event_flags)]
    #[inline]
    pub fn event_flags_mask(&self) -> u32 {
        self.inner.event_flags_mask
    }

    #[cfg(event_flags)]
    #[inline]
    pub fn event_flags_mode(&self) -> EventFlagsMode {
        self.inner.event_flags_mode
    }
}

impl Drop for Thread {
    fn drop(&mut self) {
        debug_assert!(self.sched_node.is_detached());
        // The thread must have been detached from its owning process's
        // thread list before it is dropped; otherwise the process would
        // still hold a dangling strong reference to this thread.
        #[cfg(enable_process)]
        debug_assert!(self.process_node.is_detached());
    }
}

#[must_use]
pub(crate) struct PreemptGuard {
    t: ThreadNode,
    pub status: bool,
}

impl PreemptGuard {
    #[inline(always)]
    pub fn preemptable(&self) -> bool {
        self.status
    }
}

impl Drop for PreemptGuard {
    #[inline]
    fn drop(&mut self) {
        self.t.enable_preempt();
    }
}

impl !Send for Thread {}
unsafe impl Sync for Thread {}
