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

//! Buddy blocks are aligned by absolute PFN. Only a free block's first
//! frame has a head tag and contains a list node. All interiors are FREE.

use super::{FrameAlgorithm, FrameState, PAGE_SIZE};
use crate::mm::{kernel_phys_to_virt, PhysicalAddress};
use blueos_infra::{
    impl_simple_intrusive_adapter,
    list::typed_ilist::{List, ListHead},
};

/// Free lists for orders `0..MAX_ORDER`. Order zero holds one page.
pub struct BuddyAllocator<const MAX_ORDER: usize = 11> {
    base_pfn: usize,
    lists: [List<FreeBlock, FreeBlockOffset>; MAX_ORDER],
}

// SAFETY: the pool lock serializes all access on every CPU. Nodes reside
// in exclusive direct-mapped RAM. The pool fixes the sentinel addresses
// before linking and never moves them while the index is in use.
unsafe impl<const MAX_ORDER: usize> Send for BuddyAllocator<MAX_ORDER> {}

struct FreeBlock {
    lh: ListHead<FreeBlock, FreeBlockOffset>,
}

impl_simple_intrusive_adapter!(FreeBlockOffset, FreeBlock, lh);

impl<const MAX_ORDER: usize> BuddyAllocator<MAX_ORDER> {
    // A linked block stores its order as the first page's metadata.
    // Order zero must remain distinct from an unlinked free page.
    fn block_order(state: FrameState) -> Option<usize> {
        let order = state.free_metadata()? as usize;
        assert!(order < MAX_ORDER);
        Some(order)
    }

    fn block(&self, index: usize) -> *mut FreeBlock {
        let pa = PhysicalAddress::new((self.base_pfn + index) * PAGE_SIZE);
        kernel_phys_to_virt(pa).into_raw() as *mut FreeBlock
    }

    fn insert(&mut self, states: &mut [FrameState], index: usize, order: usize) {
        assert_eq!(states[index], FrameState::FREE);
        debug_assert!((self.base_pfn + index).is_multiple_of(1 << order));
        let block = self.block(index);
        // SAFETY: only unlinked, exclusive free frames reach this point.
        // Initialize before borrowing. The pool keeps the storage live and
        // stationary until remove detaches this node under the same lock.
        unsafe {
            block.write(FreeBlock {
                lh: ListHead::new(),
            });
            let _link = self.lists[order]
                .push(&mut *block)
                .expect("link fresh block");
        }
        states[index] = FrameState::free_with_metadata(order as u32);
    }

    fn remove(&mut self, states: &mut [FrameState], index: usize, order: usize) {
        assert_eq!(Self::block_order(states[index]), Some(order));
        let block = self.block(index);
        // SAFETY: the head tag proves the page contains a live node.
        // Its neighbors are stable and no other walker holds a reference.
        assert!(unsafe { ListHead::detach(&mut (*block).lh) });
        states[index] = FrameState::FREE;
    }

    /// Partition an unlinked free interval into maximal aligned blocks.
    /// Used both at boot and to return the unused suffix of a split block.
    fn insert_range(&mut self, states: &mut [FrameState], mut start: usize, end: usize) {
        while start < end {
            let alignment = (self.base_pfn + start).trailing_zeros() as usize;
            let order = alignment
                .min((end - start).ilog2() as usize)
                .min(MAX_ORDER - 1);
            self.insert(states, start, order);
            start += 1 << order;
        }
    }

    fn find_run(&self, states: &[FrameState], count: usize, align: usize) -> Option<usize> {
        let min_order = count.next_power_of_two().max(align).ilog2() as usize;
        if let Some(block) = self.lists.iter().skip(min_order).find_map(List::front) {
            // Both addresses are in the same linear direct map. Avoid taking
            // the kernel mapper lock while holding the frame allocator lock.
            let offset = core::ptr::from_ref(block).addr() - self.block(0).addr();
            return Some(offset / PAGE_SIZE);
        }

        // A valid exact run can span adjacent blocks, even above MAX_ORDER.
        // Search without unlinking anything so a failure is atomic. An
        // aligned start inside a block implies its head is already aligned.
        let mut index = 0;
        let mut run = 0;
        while index < states.len() {
            if let Some(order) = Self::block_order(states[index]) {
                let pages = 1 << order;
                if run != 0 || (self.base_pfn + index).is_multiple_of(align) {
                    run += pages;
                    if run >= count {
                        return Some(index + pages - run);
                    }
                }
                index += pages;
            } else {
                run = 0;
                index += 1;
            }
        }
        None
    }
}

impl<const MAX_ORDER: usize> FrameAlgorithm for BuddyAllocator<MAX_ORDER> {
    fn new(base_pfn: usize, _: &[FrameState]) -> Self {
        assert!((1..=usize::BITS as usize).contains(&MAX_ORDER));
        Self {
            base_pfn,
            lists: [const { List::new() }; MAX_ORDER],
        }
    }

    unsafe fn init(&mut self, states: &mut [FrameState]) {
        for list in &mut self.lists {
            assert!(list.init());
        }
        let mut index = 0;
        while index < states.len() {
            if states[index] != FrameState::FREE {
                index += 1;
                continue;
            }
            let start = index;
            while index < states.len() && states[index] == FrameState::FREE {
                index += 1;
            }
            self.insert_range(states, start, index);
        }
    }

    unsafe fn allocate(
        &mut self,
        states: &mut [FrameState],
        count: usize,
        align_pages: usize,
    ) -> Option<usize> {
        let first = self.find_run(states, count, align_pages)?;
        let end = first + count;
        let mut index = first;
        while index < end {
            let order = Self::block_order(states[index]).expect("missing free block head");
            self.remove(states, index, order);
            index += 1 << order;
        }
        self.insert_range(states, end, index);
        Some(first)
    }

    unsafe fn release(&mut self, states: &mut [FrameState], mut index: usize) {
        let mut order = 0;
        while order + 1 < MAX_ORDER {
            let buddy_pfn = (self.base_pfn + index) ^ (1 << order);
            let Some(buddy) = buddy_pfn.checked_sub(self.base_pfn) else {
                break;
            };
            if states.get(buddy).copied().and_then(Self::block_order) != Some(order) {
                break;
            }
            self.remove(states, buddy, order);
            index = index.min(buddy);
            order += 1;
        }
        self.insert(states, index, order);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mm::paging::frame::tests::Fixture;
    use blueos_test_macro::test;

    #[test]
    fn buddy_split_and_merge_waits_for_last_owner() {
        type Buddy = BuddyAllocator<4>;
        let fixture = Fixture::<8, Buddy>::with_backing([FrameState::FREE; 8], false);
        let allocator = fixture.frame_allocator();
        let base = fixture.base();
        let snapshot = || {
            let guard = allocator.state.lock();
            let states = &guard.as_ref().unwrap().states;
            core::array::from_fn::<_, 8, _>(|i| states[i])
        };
        let initial = snapshot();
        assert_eq!(Buddy::block_order(initial[0]), Some(3));
        let run = allocator.alloc_owned_frames(3).unwrap();
        assert_eq!(run.address(), base);
        let split = snapshot();
        assert_eq!(Buddy::block_order(split[3]), Some(0));
        assert_eq!(Buddy::block_order(split[4]), Some(2));
        let shared = fixture.frame(1);
        allocator.retain_frame(shared).unwrap();
        drop(run);
        assert!(allocator.is_exclusive(shared));
        assert_eq!(allocator.largest_free_run(), Some(6));
        assert!(allocator.alloc_frames(7).is_none());
        // SAFETY: the sole retained reference was never mapped.
        unsafe { allocator.free_frame(shared) }.unwrap();
        assert_eq!(snapshot(), initial);
        assert_eq!(allocator.alloc_owned_frames(8).unwrap().address(), base);
    }

    #[test]
    fn buddy_exact_runs_span_orders_and_respect_holes() {
        // Limit blocks to four pages. Compare every request with an independent
        // page-by-page search over an unaligned pool containing reserved holes.
        let (f, r) = (FrameState::FREE, FrameState::RESERVED);
        let layout = [f, f, f, f, f, f, f, f, f, r, f, f, r, f, f, f];
        let fixture = Fixture::<16, BuddyAllocator<3>>::with_backing(layout, true);
        let allocator = fixture.frame_allocator();
        let base = fixture.base().into_raw() / PAGE_SIZE;
        for align in [1, 2, 4, 8, 16] {
            for count in 1..=layout.len() {
                let possible = layout.windows(count).enumerate().any(|(i, run)| {
                    (base + i).is_multiple_of(align) && run.iter().all(|s| s.is_free())
                });
                let run = allocator.alloc_owned_frames_aligned(count, align);
                assert_eq!(run.is_some(), possible);
                if let Some(run) = run {
                    let pfn = run.address().into_raw() / PAGE_SIZE;
                    assert!(pfn.is_multiple_of(align));
                    let i = pfn - base;
                    assert!(layout[i..i + count].iter().all(|s| s.is_free()));
                    assert_eq!(allocator.frame_stats().unwrap().free, 14 - count);
                }
                assert_eq!(allocator.largest_free_run(), Some(9));
                assert_eq!(allocator.frame_stats().unwrap().free, 14);
            }
        }
    }
}
