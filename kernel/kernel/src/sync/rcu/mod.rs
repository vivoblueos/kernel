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

//! Read-copy-update for short, non-sleeping read-side critical sections.
//! Readers can nest and may be preempted. Writers publish initialized data and
//! retire the unlinked allocation. The shared asynk executor runs destructors after all
//! readers that could have observed the old link have left their sections.
//! Destructors run on the poller and must be short and nonblocking.

mod list;
pub use list::{RcuCursorMut, RcuIter, RcuList, RcuListReadGuard};

use super::SpinLock;
use crate::{asynk, types::NotThreadSafe};
use alloc::{boxed::Box, sync::Arc, vec::Vec};
use core::{
    future::poll_fn,
    marker::PhantomData,
    mem,
    ops::Deref,
    ptr::NonNull,
    sync::atomic::{AtomicPtr, AtomicUsize, Ordering},
    task::{Poll, Waker},
};

static CURRENT: AtomicUsize = AtomicUsize::new(0);
static READERS: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];
// Only the collector rotates epochs and waits for a slot to drain.
static DRAIN_WAKER: SpinLock<Option<Waker>> = SpinLock::new(None);

/// Keeps every object read through this guard alive. Keep the section short
/// and release it before blocking or waiting for a grace period.
#[must_use]
pub struct RcuReadGuard {
    epoch: usize,
    _local: NotThreadSafe,
}

impl Drop for RcuReadGuard {
    fn drop(&mut self) {
        if READERS[self.epoch].fetch_sub(1, Ordering::SeqCst) == 1
            && self.epoch != CURRENT.load(Ordering::SeqCst)
        {
            let waiter = DRAIN_WAKER.irqsave_lock().take();
            if let Some(waker) = waiter {
                waker.wake();
            }
        }
    }
}

/// Enter the global read-side critical section. Guards may be nested.
pub fn read_lock() -> RcuReadGuard {
    loop {
        let index = CURRENT.load(Ordering::SeqCst);
        let count = &READERS[index];
        count
            .fetch_update(Ordering::SeqCst, Ordering::SeqCst, |n| n.checked_add(1))
            .expect("too many RCU read guards");
        let guard = RcuReadGuard {
            epoch: index,
            _local: NotThreadSafe,
        };
        // In the single SC order either we validate before the flip (so
        // the collector sees our count), or we observe the new epoch and
        // retry before loading any protected pointer. If the bit has
        // cycled, we have registered in the current epoch before reading.
        if CURRENT.load(Ordering::SeqCst) == index {
            return guard;
        }
    }
}

/// Await a grace period from outside a read section or write cursor. Dropping
/// this future after submission does not interrupt the collector's grace period.
pub async fn synchronize_rcu() {
    let completion = Arc::new(SpinLock::new(Completion::Waiting(None)));
    submit([Callback::Notify(completion.clone())]);
    poll_fn(|cx| match &mut *completion.irqsave_lock() {
        Completion::Done => Poll::Ready(()),
        Completion::Waiting(waiter) => {
            *waiter = Some(cx.waker().clone());
            Poll::Pending
        }
    })
    .await;
}

enum Completion {
    Waiting(Option<Waker>),
    Done,
}

// Keep ownership as a raw pointer until the grace period ends. Constructing a
// Box on unlink would assert exclusive access while readers can still borrow it.
struct Retired {
    ptr: NonNull<()>,
    destroy: unsafe fn(NonNull<()>),
}

// Only Send values enter the queue. Destruction consumes the unique record;
// sharing a reference to the record provides no access to the allocation.
unsafe impl Send for Retired {}
unsafe impl Sync for Retired {}

impl Retired {
    /// The caller transfers a Box allocation that has been unlinked exactly once.
    unsafe fn new<T: Send + 'static>(ptr: NonNull<T>) -> Self {
        unsafe fn destroy<T>(ptr: NonNull<()>) {
            unsafe { drop(Box::from_raw(ptr.cast::<T>().as_ptr())) };
        }
        Self {
            ptr: ptr.cast(),
            destroy: destroy::<T>,
        }
    }
}

enum Callback {
    Free(Retired),
    Notify(Arc<SpinLock<Completion>>),
}

struct ReclaimQueue {
    pending: Vec<Callback>,
    started: bool,
    idle: Option<Waker>,
}

static QUEUE: SpinLock<ReclaimQueue> = SpinLock::new(ReclaimQueue {
    pending: Vec::new(),
    started: false,
    idle: None,
});

fn retire(batch: impl IntoIterator<Item = Retired>) {
    submit(batch.into_iter().map(Callback::Free));
}

fn submit(batch: impl IntoIterator<Item = Callback>) {
    let (start, idle) = {
        let mut queue = QUEUE.irqsave_lock();
        queue.pending.extend(batch);
        (!mem::replace(&mut queue.started, true), queue.idle.take())
    };
    if start {
        asynk::spawn(reclaim());
    } else if let Some(waker) = idle {
        waker.wake();
    }
}

async fn reclaim() {
    let mut processed = 0;
    loop {
        let batch = poll_fn(|cx| {
            let mut queue = QUEUE.irqsave_lock();
            if queue.pending.is_empty() {
                queue.idle = Some(cx.waker().clone());
                Poll::Pending
            } else {
                Poll::Ready(mem::take(&mut queue.pending))
            }
        })
        .await;

        let old = CURRENT.fetch_xor(1, Ordering::SeqCst);
        poll_fn(|cx| {
            let mut waiter = DRAIN_WAKER.irqsave_lock();
            // Checking under the registration lock pairs with the last reader
            // taking the waker, including an exit between the flip and poll.
            if READERS[old].load(Ordering::SeqCst) == 0 {
                *waiter = None;
                Poll::Ready(())
            } else {
                *waiter = Some(cx.waker().clone());
                Poll::Pending
            }
        })
        .await;

        for callback in batch {
            match callback {
                // SAFETY: every allocation was unlinked before the epoch flip.
                Callback::Free(item) => unsafe { (item.destroy)(item.ptr) },
                Callback::Notify(completion) => {
                    let previous = mem::replace(&mut *completion.irqsave_lock(), Completion::Done);
                    if let Completion::Waiting(Some(waker)) = previous {
                        waker.wake();
                    }
                }
            }
            // Share the executor under sustained retirement, even if a grace
            // period completes immediately and the next batch is already queued.
            processed += 1;
            if processed == 32 {
                processed = 0;
                asynk::yield_now().await;
            }
        }
    }
}

/// An owned, always-present object published to RCU readers.
pub struct RcuPtr<T: Send + Sync + 'static> {
    ptr: AtomicPtr<T>,
    _owns: PhantomData<Box<T>>,
}

/// Borrows one published version until this guard goes out of scope.
#[must_use]
pub struct RcuRef<'a, T> {
    value: &'a T,
    _guard: RcuReadGuard,
}

impl<T> Deref for RcuRef<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        self.value
    }
}

impl<T: Send + Sync + 'static> RcuPtr<T> {
    pub fn new(value: T) -> Self {
        Self {
            ptr: AtomicPtr::new(Box::into_raw(Box::new(value))),
            _owns: PhantomData,
        }
    }

    /// Load one version and hold the read section for as long as it is borrowed.
    pub fn load(&self) -> RcuRef<'_, T> {
        let guard = read_lock();
        // SAFETY: self is borrowed for the lifetime of RcuRef. The embedded
        // guard pins this allocation, and Deref ties all reborrows to the guard.
        let value = unsafe { &*self.ptr.load(Ordering::Acquire) };
        RcuRef {
            value,
            _guard: guard,
        }
    }

    /// Borrow using an existing read section, which can cover several objects.
    pub fn read<'a>(&'a self, _guard: &'a RcuReadGuard) -> &'a T {
        // SAFETY: the borrow keeps self alive, and the guard protects any
        // replaced allocation. Acquire pairs with publication by replace.
        unsafe { &*self.ptr.load(Ordering::Acquire) }
    }

    /// Publish a new value from thread context. Concurrent replacements are
    /// serialized by the swap; each old value is retired exactly once.
    pub fn replace(&self, value: T) {
        let old = self
            .ptr
            .swap(Box::into_raw(Box::new(value)), Ordering::AcqRel);
        retire([unsafe { Retired::new(NonNull::new(old).unwrap()) }]);
    }
}

impl<T: Send + Sync + 'static> Drop for RcuPtr<T> {
    fn drop(&mut self) {
        // Exclusive ownership excludes every read borrowing this RcuPtr.
        unsafe { drop(Box::from_raw(*self.ptr.get_mut())) };
    }
}

#[cfg(test)]
mod tests;
