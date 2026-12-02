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

use super::{read_lock, retire, RcuReadGuard, Retired};
use crate::sync::{SpinLockIrq, SpinLockIrqGuard};
use alloc::{boxed::Box, vec::Vec};
use core::{
    marker::PhantomData,
    mem,
    ptr::{self, NonNull},
    sync::atomic::{AtomicPtr, Ordering},
};

struct Node<T> {
    next: AtomicPtr<Node<T>>,
    value: T,
}

impl<T> Node<T> {
    fn alloc(value: T, next: *mut Self) -> *mut Self {
        Box::into_raw(Box::new(Self {
            value,
            next: AtomicPtr::new(next),
        }))
    }
}

/// An owned singly linked list. Readers may observe concurrent insertions and
/// removals; each node they visit remains valid for their entire read section.
pub struct RcuList<T: Send + Sync + 'static> {
    head: AtomicPtr<Node<T>>,
    writers: SpinLockIrq<()>,
}

impl<T: Send + Sync + 'static> RcuList<T> {
    pub const fn new() -> Self {
        Self {
            head: AtomicPtr::new(ptr::null_mut()),
            writers: SpinLockIrq::new(()),
        }
    }

    /// Enter a read section. The returned view can be traversed repeatedly.
    pub fn read(&self) -> RcuListReadGuard<'_, T> {
        RcuListReadGuard {
            list: self,
            guard: read_lock(),
        }
    }

    /// Traverse under an existing read section shared with other RCU objects.
    pub fn iter<'a>(&'a self, _guard: &'a RcuReadGuard) -> RcuIter<'a, T> {
        RcuIter {
            next: self.head.load(Ordering::Acquire),
            _borrow: PhantomData,
        }
    }

    /// Serialize writers and mask local interrupts. Keep the scan short and
    /// release the cursor before blocking or acquiring another writer cursor.
    /// Create and drop cursors in thread context.
    pub fn cursor_mut(&self) -> RcuCursorMut<'_, T> {
        let writer = self.writers.lock();
        RcuCursorMut {
            _writer: writer,
            link: &self.head,
            retired: RetireOnDrop(Vec::new()),
            _local: crate::types::NotThreadSafe,
        }
    }
}

impl<T: Send + Sync + 'static> Drop for RcuList<T> {
    fn drop(&mut self) {
        // Exclusive access excludes live cursors, iterators and their items.
        let mut ptr = *self.head.get_mut();
        while !ptr.is_null() {
            let mut node = unsafe { Box::from_raw(ptr) };
            ptr = *node.next.get_mut();
        }
    }
}

/// Iterators and their yielded references borrow this guard, so a caller may
/// keep an item after dropping its iterator while the read section is alive.
#[must_use]
pub struct RcuListReadGuard<'a, T: Send + Sync + 'static> {
    list: &'a RcuList<T>,
    guard: RcuReadGuard,
}

impl<T: Send + Sync + 'static> RcuListReadGuard<'_, T> {
    pub fn iter(&self) -> RcuIter<'_, T> {
        self.list.iter(&self.guard)
    }
}

pub struct RcuIter<'a, T> {
    next: *mut Node<T>,
    _borrow: PhantomData<&'a T>,
}

impl<'a, T> Iterator for RcuIter<'a, T> {
    type Item = &'a T;

    fn next(&mut self) -> Option<Self::Item> {
        // SAFETY: the list and guard outlive every yielded reference. Removal
        // preserves the outgoing link, including when successors also retire.
        let node = unsafe { self.next.as_ref()? };
        self.next = node.next.load(Ordering::Acquire);
        Some(&node.value)
    }
}

/// Points at the incoming link of the current node, or the final empty link.
#[must_use]
pub struct RcuCursorMut<'a, T: Send + Sync + 'static> {
    link: &'a AtomicPtr<Node<T>>,
    // Fields drop in declaration order: release the lock and restore IRQs
    // before submitting removed nodes to the collector.
    _writer: SpinLockIrqGuard<'a, ()>,
    retired: RetireOnDrop,
    // The IRQ state held by the writer must be restored on the same CPU.
    _local: crate::types::NotThreadSafe,
}

impl<T: Send + Sync + 'static> RcuCursorMut<'_, T> {
    fn node(&self) -> Option<&Node<T>> {
        // The writer lock keeps the current node linked.
        unsafe { self.link.load(Ordering::Relaxed).as_ref() }
    }

    pub fn current(&self) -> Option<&T> {
        self.node().map(|node| &node.value)
    }

    pub fn move_next(&mut self) {
        if let Some(node) = unsafe { self.link.load(Ordering::Relaxed).as_ref() } {
            // This node becomes the predecessor. A forward-only cursor cannot
            // remove its predecessor while borrowing this link.
            self.link = &node.next;
        }
    }

    /// Insert before current, retaining current. At end, append and stay at end.
    pub fn insert_before(&mut self, value: T) {
        let new = Node::alloc(value, self.link.load(Ordering::Relaxed));
        self.link.store(new, Ordering::Release);
        self.link = unsafe { &(*new).next };
    }

    /// Insert after current, retaining current. At end, append and select it.
    pub fn insert_after(&mut self, value: T) {
        let link = self.node().map_or(self.link, |node| &node.next);
        let new = Node::alloc(value, link.load(Ordering::Relaxed));
        link.store(new, Ordering::Release);
    }

    /// Unlink current and select its successor. Its outgoing link remains
    /// intact for readers that have already reached it.
    pub fn remove_current(&mut self) -> bool {
        let Some(ptr) = NonNull::new(self.link.load(Ordering::Relaxed)) else {
            return false;
        };
        let next = unsafe { ptr.as_ref() }.next.load(Ordering::Relaxed);
        self.link.store(next, Ordering::Release);
        self.retired.0.push(unsafe { Retired::new(ptr) });
        true
    }
}

#[must_use]
struct RetireOnDrop(Vec<Retired>);

impl Drop for RetireOnDrop {
    fn drop(&mut self) {
        if !self.0.is_empty() {
            retire(mem::take(&mut self.0));
        }
    }
}
