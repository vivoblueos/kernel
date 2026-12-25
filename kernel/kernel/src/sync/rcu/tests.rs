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

use super::*;
use crate::{scheduler, thread, time::Tick, types::Arc};
use blueos_test_macro::test;

struct Value {
    id: usize,
    drops: Arc<AtomicUsize>,
}

impl Drop for Value {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::Release);
    }
}

#[track_caller]
fn until(mut condition: impl FnMut() -> bool) {
    let start = Tick::now();
    while !condition() {
        assert!(Tick::now().since(start).0 < blueos_kconfig::CONFIG_TICKS_PER_SECOND as usize * 5);
        scheduler::yield_me();
    }
}

#[test]
fn rcu_pointer_reclaims_with_new_reader_active() {
    let drops = Arc::new(AtomicUsize::new(0));
    let value = |id| Value {
        id,
        drops: drops.clone(),
    };
    {
        let ptr = RcuPtr::new(value(1));
        let new = {
            let nested = read_lock();
            let new = {
                let old = ptr.load();
                let epoch = CURRENT.load(Ordering::SeqCst);
                ptr.replace(value(2));
                until(|| CURRENT.load(Ordering::SeqCst) != epoch);
                let new = ptr.load();
                assert_eq!(new.id, 2);
                assert_eq!(old.id, 1);
                new
            };
            assert_eq!(ptr.read(&nested).id, 2);
            assert_eq!(drops.load(Ordering::Acquire), 0);
            new
        };
        // Keep the new guard alive while the collector drops the old value.
        until(|| drops.load(Ordering::Acquire) == 1);
        assert_eq!(new.id, 2);
    }
    assert_eq!(drops.load(Ordering::Acquire), 2);
}

#[test]
fn rcu_list_traverses_removed_nodes() {
    let drops = Arc::new(AtomicUsize::new(0));
    let list = Arc::new(RcuList::new());
    {
        let mut cursor = list.cursor_mut();
        assert!(!cursor.remove_current());
        for id in 1..=4 {
            cursor.insert_before(Value {
                id,
                drops: drops.clone(),
            });
        }
        assert!(cursor.current().is_none());
    }

    let view = list.read();
    let mut iter = view.iter();
    let head = iter.next().unwrap();
    assert_eq!(head.id, 1);

    let done = Arc::new(AtomicUsize::new(0));
    let written = done.clone();
    let writer_list = list.clone();
    let writer_drops = drops.clone();
    thread::spawn(move || {
        let value = |id| Value {
            id,
            drops: writer_drops.clone(),
        };
        let mut cursor = writer_list.cursor_mut();
        cursor.move_next();
        assert_eq!(cursor.current().unwrap().id, 2);
        assert!(cursor.remove_current());
        assert_eq!(cursor.current().unwrap().id, 3);
        assert!(cursor.remove_current());
        assert_eq!(cursor.current().unwrap().id, 4);
        cursor.insert_before(value(5));
        assert_eq!(cursor.current().unwrap().id, 4);
        cursor.insert_after(value(6));
        cursor.move_next();
        assert_eq!(cursor.current().unwrap().id, 6);
        cursor.move_next();
        cursor.insert_after(value(7));
        assert_eq!(cursor.current().unwrap().id, 7);
        assert!(cursor.remove_current());
        assert!(cursor.current().is_none());
        drop(cursor);
        written.store(1, Ordering::Release);
    })
    .unwrap();

    until(|| done.load(Ordering::Acquire) == 1);
    assert_eq!(drops.load(Ordering::Acquire), 0);
    // The iterator was already on the removed 2 -> 3 chain. The unchanged
    // outgoing links lead back to live node 4 and its new successor.
    assert!(iter.map(|v| v.id).eq([2, 3, 4, 6]));
    assert_eq!(head.id, 1);
    assert!(view.iter().map(|v| v.id).eq([1, 5, 4, 6]));
    drop(view);
    until(|| drops.load(Ordering::Acquire) == 3);
    drop(list);
    // The writer thread may still hold its Arc until its closure returns.
    until(|| drops.load(Ordering::Acquire) == 7);
}

#[test]
fn rcu_reclaims_on_shared_async_poller() {
    struct RecordWorker(Arc<AtomicUsize>);

    impl Drop for RecordWorker {
        fn drop(&mut self) {
            self.0
                .store(scheduler::current_thread_id(), Ordering::Release);
        }
    }

    let worker = Arc::new(AtomicUsize::new(0));
    let ptr = RcuPtr::new(RecordWorker(worker.clone()));
    let retire_one = || {
        worker.store(0, Ordering::Release);
        ptr.replace(RecordWorker(worker.clone()));
        until(|| worker.load(Ordering::Acquire) != 0);
        worker.load(Ordering::Acquire)
    };
    let first = retire_one();
    asynk::block_on(async move {
        assert_eq!(first, scheduler::current_thread_id());
    });
    assert_eq!(first, retire_one());
}

#[test]
fn rcu_overlapping_grace_periods() {
    // A second synchronizer must not reuse the first one's counter slot while
    // a reader of either generation is still registered there.
    let done = Arc::new(AtomicUsize::new(0));
    let start_waiter = || {
        let done = done.clone();
        asynk::spawn(async move {
            synchronize_rcu().await;
            done.fetch_add(1, Ordering::Release);
        });
    };
    let first = read_lock();
    let epoch = CURRENT.load(Ordering::SeqCst);
    start_waiter();
    until(|| CURRENT.load(Ordering::SeqCst) != epoch);
    let second = read_lock();
    start_waiter();
    drop(first);
    until(|| done.load(Ordering::Acquire) == 1);
    assert_eq!(CURRENT.load(Ordering::SeqCst), epoch);
    drop(second);
    until(|| done.load(Ordering::Acquire) == 2);
}
