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

//! Physical frame ownership backed by a static array of per-page states.
//!
//! Paging systems use `instance()` for page tables, kernel heap backing and
//! user pages. Prefer `alloc_owned_frames` for rollback during construction and
//! `alloc_zeroed_frame` before exposing a page to users. Guards return frames
//! on drop; `into_raw` transfers ownership to a mapping's lifecycle manager.

pub mod buddy;
pub mod first_fit;
mod state;

pub use state::FrameState;

use super::{FrameDeallocationError, FrameStats, FrameUsage};
use crate::{
    mm::{kernel_phys_to_virt, memory_bank::MemoryRegion, paging::PageFormat, PhysicalAddress},
    sync::SpinLockIrq,
};

#[cfg(test)]
pub(crate) mod tests;

const PHYS_BASE: usize = crate::boards::PHYS_DRAM_BASE as usize;
const PAGE_SIZE: usize = <crate::arch::page::PageEntry as PageFormat>::PAGE_SIZE;
const FRAME_COUNT: usize = crate::boards::PHYS_DRAM_SIZE as usize / PAGE_SIZE;
static mut STATES: [FrameState; FRAME_COUNT] = [FrameState::FREE; FRAME_COUNT];

/// Placement policy for a single physical frame pool. All calls run under
/// the pool's IRQ-saving lock and must neither block nor allocate from the heap.
/// Only metadata on free pages may be changed by a policy.
pub trait FrameAlgorithm {
    /// Construct a movable policy. Indices are relative to `base_pfn`.
    fn new(base_pfn: usize, states: &[FrameState]) -> Self;

    /// Build the free index after the policy reaches its final address.
    ///
    /// # Safety
    /// Call once. The policy must stay in place while in use. Free frames
    /// must be exclusive, writable direct-mapped RAM throughout membership.
    unsafe fn init(&mut self, _states: &mut [FrameState]) {}

    /// Remove an aligned run from the index, restoring its entries to `FrameState::FREE`.
    /// Failure changes nothing. Alignment is absolute, in pages.
    ///
    /// # Safety
    /// Use the initialized pool and its original, synchronized state array.
    /// Count must be positive and alignment a power of two.
    unsafe fn allocate(
        &mut self,
        states: &mut [FrameState],
        count: usize,
        align_pages: usize,
    ) -> Option<usize>;

    /// # Safety
    /// Same pool as `init`. The page at `index` has just lost its final
    /// reference and must be exclusively available for insertion.
    unsafe fn release(&mut self, states: &mut [FrameState], index: usize);
}

struct AllocatorState<A> {
    base: usize,
    states: &'static mut [FrameState],
    stats: FrameStats,
    algorithm: A,
}

impl<A: FrameAlgorithm> AllocatorState<A> {
    fn new(base: usize, states: &'static mut [FrameState]) -> Self {
        let total = states.len();
        let free = states.iter().filter(|s| s.is_free()).count();
        let reserved = states
            .iter()
            .filter(|s| **s == FrameState::RESERVED)
            .count();
        let allocated = total - reserved - free;
        Self {
            base,
            algorithm: A::new(base / PAGE_SIZE, states),
            states,
            stats: FrameStats {
                total,
                reserved,
                allocated,
                free,
                peak_allocated: allocated,
            },
        }
    }

    fn index(&self, frame: PhysicalAddress) -> Option<usize> {
        let offset = frame.into_raw().checked_sub(self.base)?;
        offset
            .is_multiple_of(PAGE_SIZE)
            .then_some(offset / PAGE_SIZE)
    }
}

type DefaultAlgorithm = buddy::BuddyAllocator;

/// Serializes placement, frame ownership and accounting in one critical section.
pub struct GlobalFrameAllocator<A = DefaultAlgorithm> {
    state: SpinLockIrq<Option<AllocatorState<A>>>,
}

static GLOBAL: GlobalFrameAllocator = GlobalFrameAllocator::new();

impl GlobalFrameAllocator {
    pub(crate) const fn new() -> Self {
        Self {
            state: SpinLockIrq::new(None),
        }
    }

    pub fn instance() -> &'static Self {
        &GLOBAL
    }

    /// Initialize the system allocator using the board's physical memory map.
    ///
    /// Returns `None` if already initialized, the page size is not a nonzero
    /// power of two, the base is misaligned, or the physical range overflows.
    ///
    /// # Safety
    /// Only call this on [`Self::instance`], which exclusively owns `STATES`.
    /// Free pages must be valid RAM exclusively owned by this allocator and
    /// must not overlap any live objects, including the allocator itself.
    /// Every free page must be writable through the kernel direct map. The RAM
    /// must remain valid for the lifetime of all returned frames.
    pub unsafe fn init(&self, regions: &[MemoryRegion]) -> Option<()> {
        let mut state = self.state.lock();
        if state.is_some() || !core::ptr::eq(self, Self::instance()) {
            return None;
        }
        // SAFETY: only GLOBAL may take STATES, once, under this lock.
        let states = unsafe { &mut *core::ptr::addr_of_mut!(STATES) };
        let page_size = PAGE_SIZE;
        let base = PHYS_BASE;

        if !page_size.is_power_of_two() || base & (page_size - 1) != 0 {
            return None;
        }
        let size = states.len().checked_mul(page_size)?;
        let end = base.checked_add(size)?;
        states.fill(FrameState::RESERVED);
        for region in regions.iter().filter(|r| !r.is_reserved) {
            let start = region.base.into_raw();
            let region_end = start.checked_add(region.size)?;
            let start = start.max(base);
            let region_end = region_end.min(end);
            if start >= region_end {
                continue;
            }
            let first = (start - base).div_ceil(page_size);
            let last = (region_end - base) / page_size;
            if first < last {
                states[first..last].fill(FrameState::FREE);
            }
        }

        let pool = state.insert(AllocatorState::new(base, states));
        // SAFETY: GLOBAL never moves or replaces this initialized pool.
        // The caller guarantees exclusive direct-map access to free pages.
        unsafe { pool.algorithm.init(pool.states) };
        Some(())
    }
}

impl<A: FrameAlgorithm> GlobalFrameAllocator<A> {
    pub fn usage(&self) -> Option<FrameUsage> {
        let stats = self.frame_stats()?;
        Some(FrameUsage::new(stats.total - stats.free, stats.total))
    }

    /// Snapshot the physical frame counts under the allocator lock.
    pub fn frame_stats(&self) -> Option<FrameStats> {
        Some(self.state.lock().as_ref()?.stats)
    }

    /// Return the longest contiguous free run, in pages.
    pub fn largest_free_run(&self) -> Option<usize> {
        let state = self.state.lock();
        let state = state.as_ref()?;
        let mut largest = 0;
        let mut run = 0;
        for frame in state.states.iter() {
            if frame.is_free() {
                run += 1;
                largest = largest.max(run);
            } else {
                run = 0;
            }
        }
        Some(largest)
    }

    /// Allocate one frame without clearing its previous contents.
    pub fn alloc_frame(&self) -> Option<PhysicalAddress> {
        self.alloc_frames(1)
    }

    /// Allocate a contiguous run atomically, leaving state unchanged on failure.
    /// The returned pages are owned by the caller until `free_frames`.
    pub fn alloc_frames(&self, count: usize) -> Option<PhysicalAddress> {
        self.alloc_frames_aligned(count, 1)
    }

    /// Allocate contiguous pages aligned to an absolute physical address.
    /// `align_pages` must be a nonzero power of two. Invalid requests and
    /// searches without a suitable run leave all allocator state unchanged.
    pub fn alloc_frames_aligned(
        &self,
        count: usize,
        align_pages: usize,
    ) -> Option<PhysicalAddress> {
        let mut state = self.state.lock();
        let state = state.as_mut()?;
        if count == 0 || count > state.stats.free || !align_pages.is_power_of_two() {
            return None;
        }
        align_pages.checked_mul(PAGE_SIZE)?;
        // SAFETY: the lock protects the initialized pool and its free index.
        let first = unsafe { state.algorithm.allocate(state.states, count, align_pages)? };
        // A policy may choose placement, but cannot grant ownership of a
        // reserved or live page, even if its free index is inconsistent.
        let run = &mut state.states[first..first + count];
        assert!(run.iter().all(|s| *s == FrameState::FREE));
        let address = state.base + first * PAGE_SIZE;
        assert_eq!(address / PAGE_SIZE % align_pages, 0);
        run.fill(FrameState::allocated(1));
        state.stats.allocated += count;
        state.stats.free -= count;
        state.stats.peak_allocated = state.stats.peak_allocated.max(state.stats.allocated);
        Some(PhysicalAddress::new(address))
    }

    /// # Safety
    /// The caller must own one live reference from this allocator and stop
    /// all CPU and device accesses relying on it before releasing it.
    pub unsafe fn free_frame(&self, frame: PhysicalAddress) -> Result<(), FrameDeallocationError> {
        unsafe { self.free_frames(frame, 1) }
    }

    /// Release a contiguous allocation, validating the entire range first.
    /// Errors leave every frame unchanged. Checks diagnose invalid addresses,
    /// reserved frames and duplicate frees; they cannot establish ownership.
    ///
    /// # Safety
    /// The caller must own one reference to each page and retire all mappings
    /// and device accesses relying on those references. Do not release a
    /// reference still owned by a `FrameAllocation`.
    pub unsafe fn free_frames(
        &self,
        frame: PhysicalAddress,
        count: usize,
    ) -> Result<(), FrameDeallocationError> {
        let mut state = self.state.lock();
        let state = state
            .as_mut()
            .ok_or(FrameDeallocationError::NotInitialized)?;
        let first = state
            .index(frame)
            .ok_or(FrameDeallocationError::InvalidRange)?;
        let end = first
            .checked_add(count)
            .filter(|end| count != 0 && *end <= state.states.len())
            .ok_or(FrameDeallocationError::InvalidRange)?;
        for frame in &state.states[first..end] {
            frame.validate_release()?;
        }
        for index in first..end {
            if state.states[index].release() {
                // SAFETY: the caller retired all users of this last reference.
                // Only the locked policy can now access the page.
                unsafe { state.algorithm.release(state.states, index) };
                state.stats.allocated -= 1;
                state.stats.free += 1;
            }
        }
        Ok(())
    }

    /// Only meaningful while holding the lock protecting the last mapping.
    /// A private anonymous frame has no other source of new references.
    pub(super) fn is_exclusive(&self, frame: PhysicalAddress) -> bool {
        let state = self.state.lock();
        let Some(state) = state.as_ref() else {
            return false;
        };
        let Some(index) = state.index(frame) else {
            return false;
        };
        state.states.get(index) == Some(&FrameState::allocated(1))
    }

    /// Add one owner to a live frame shared by multiple mappings.
    /// At 2^31 - 1 references, return `InvalidRange` without changing the count.
    pub(super) fn retain_frame(
        &self,
        frame: PhysicalAddress,
    ) -> Result<(), FrameDeallocationError> {
        let mut state = self.state.lock();
        let state = state
            .as_mut()
            .ok_or(FrameDeallocationError::NotInitialized)?;
        let index = state
            .index(frame)
            .ok_or(FrameDeallocationError::InvalidRange)?;
        state
            .states
            .get_mut(index)
            .ok_or(FrameDeallocationError::NotAllocated)?
            .retain()
    }

    /// Allocate an owned run which is automatically released on failure paths.
    pub fn alloc_owned_frames(&self, count: usize) -> Option<FrameAllocation<'_, A>> {
        self.alloc_owned_frames_aligned(count, 1)
    }

    /// Allocate an aligned run with automatic rollback until ownership transfer.
    pub fn alloc_owned_frames_aligned(
        &self,
        count: usize,
        align_pages: usize,
    ) -> Option<FrameAllocation<'_, A>> {
        Some(FrameAllocation {
            allocator: self,
            start: self.alloc_frames_aligned(count, align_pages)?,
            count,
        })
    }

    /// Allocate one frame. Initialize its contents before exposing it to users.
    pub fn alloc_owned_frame(&self) -> Option<OwnedFrame<'_, A>> {
        self.alloc_owned_frames(1).map(OwnedFrame)
    }

    /// Allocate a cleared page suitable for exposing to a user address space.
    /// Clearing finishes before ownership is returned to the caller.
    pub fn alloc_zeroed_frame(&self) -> Option<OwnedFrame<'_, A>> {
        let frame = self.alloc_owned_frame()?;
        let ptr = kernel_phys_to_virt(frame.address()).into_raw() as *mut u8;
        // SAFETY: init guarantees writable direct-map backing; frame owns it.
        unsafe { ptr.write_bytes(0, PAGE_SIZE) };
        Some(frame)
    }
}

/// A single physical page. Only the allocator can construct this guard.
#[must_use = "dropping the frame returns it to the allocator"]
pub struct OwnedFrame<'a, A: FrameAlgorithm = DefaultAlgorithm>(FrameAllocation<'a, A>);

impl<A: FrameAlgorithm> OwnedFrame<'_, A> {
    pub fn address(&self) -> PhysicalAddress {
        self.0.address()
    }

    /// Transfer the reference to the caller, typically a managed leaf.
    pub fn into_raw(self) -> PhysicalAddress {
        self.0.into_raw()
    }

    #[cfg(test)]
    pub(super) fn belongs_to(&self, allocator: &GlobalFrameAllocator<A>) -> bool {
        core::ptr::eq(self.0.allocator, allocator)
    }
}

/// Exclusive ownership of a contiguous run of physical frames.
/// Drop releases the run; transfer ownership explicitly with `into_raw` when
/// publishing it in a mapping. Hardware users must be stopped before drop.
#[must_use = "dropping the allocation immediately releases its physical frames"]
pub struct FrameAllocation<'a, A: FrameAlgorithm = DefaultAlgorithm> {
    allocator: &'a GlobalFrameAllocator<A>,
    start: PhysicalAddress,
    count: usize,
}

impl<A: FrameAlgorithm> FrameAllocation<'_, A> {
    pub fn address(&self) -> PhysicalAddress {
        self.start
    }

    pub fn count(&self) -> usize {
        self.count
    }

    /// Transfer responsibility for releasing the frames to the caller.
    pub fn into_raw(self) -> PhysicalAddress {
        let start = self.start;
        core::mem::forget(self);
        start
    }
}

impl<A: FrameAlgorithm> Drop for FrameAllocation<'_, A> {
    fn drop(&mut self) {
        // SAFETY: this guard owns the run until drop or into_raw.
        unsafe { self.allocator.free_frames(self.start, self.count) }
            .expect("invalid owned frame allocation");
    }
}
