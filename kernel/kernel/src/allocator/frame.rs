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

//! Physical page frames backing RISC-V Sv39 page tables (roadmap #1, M0).
//!
//! Lives inside `allocator` because that is the only place the buddy
//! allocator is reachable: `buddy` is a private module of `allocator`.
//!
//! Order 0 of the buddy allocator is exactly one 4 KiB page, which is also the
//! Sv39 granule, so a frame is a single order-0 allocation.

use super::{buddy, BUDDY_ALLOC};
use crate::arch::riscv::mmu::{set_frame_allocator, FrameAllocator, PAGE_SIZE};

/// Frames for Sv39 page tables, sourced from the buddy allocator.
pub struct BuddyFrameAlloc;

/// Registered once during boot; `set_frame_allocator` needs a `'static`.
static BUDDY_FRAME_ALLOC: BuddyFrameAlloc = BuddyFrameAlloc;

impl FrameAllocator for BuddyFrameAlloc {
    fn alloc_frame(&self) -> Option<usize> {
        let phys = BUDDY_ALLOC.alloc_pages_phys_addr(0)?;
        // Buddy returns whatever the previous owner left behind. A page table
        // must start zeroed: a stale entry with the V bit set would silently
        // alias whatever memory its PPN happens to name.
        //
        // Writing through a physical address is sound here because the kernel
        // runs in M-mode, which is never translated — and
        // `CONFIG_KERNEL_VIRT_OFFSET == 0` makes `phys_to_virt` the identity.
        unsafe {
            core::ptr::write_bytes(phys as *mut u8, 0, PAGE_SIZE);
        }
        Some(phys)
    }

    unsafe fn free_frame(&self, phys: usize) {
        // `pfn_to_phys(pfn) == base + (pfn << 12)`, so the pfn is recoverable
        // from the physical address. The assertion catches any future change
        // to that layout instead of freeing the wrong block.
        let pfn = BUDDY_ALLOC
            .phys_to_pfn(phys)
            .expect("frame address does not map back to its pfn");
        debug_assert_eq!(
            BUDDY_ALLOC.pfn_to_phys(pfn),
            Some(phys),
            "frame address does not map back to its pfn"
        );
        unsafe {
            BUDDY_ALLOC.free_pages_pfn(pfn, 0);
        }
    }
}

/// Hand the buddy-backed allocator to the Sv39 code.
///
/// Call once the buddy allocator is initialised — any [`crate::arch::riscv::mmu`]
/// mapping before this point fails with `MapError::NoMemory`.
pub fn init_frame_allocator() {
    set_frame_allocator(&BUDDY_FRAME_ALLOC);
}

/// Allocate one zeroed 4 KiB frame for a caller that will map it itself.
///
/// Page tables get their frames through the registered [`FrameAllocator`]
/// inside `mmu`; this is the same source exposed directly, for the *data*
/// frames that back a user image's segments and stack. Ownership stays with
/// the caller: `mmu::unmap_range` frees page-table frames but never the frames
/// they point at, so whoever allocates here must later call
/// [`free_frame_phys`].
pub fn alloc_frame_phys() -> Option<usize> {
    <BuddyFrameAlloc as FrameAllocator>::alloc_frame(&BUDDY_FRAME_ALLOC)
}

/// Reserve a contiguous run from the buddy heap and seed the first-fit
/// allocator with it.
///
/// The in-kernel paging tests (`mm::paging::tests`) use the first-fit pool as
/// private fixture backing because it can hand out contiguous runs with its
/// own metadata. On RV64 that pool is otherwise unused, so this only exists for
/// test builds and the pages are taken from buddy once.
#[cfg(all(test, paging, target_arch = "riscv64"))]
pub fn init_fixture_frame_pool() {
    use crate::mm::{
        memory_bank::MemoryRegion, paging::first_fit::FirstFitFrameAllocator, CachePolicy,
        MemFlags, MemType,
    };

    const PAGES: usize = 512;
    let Some(phys) = BUDDY_ALLOC.alloc_pages_phys_addr(PAGES.trailing_zeros() as usize) else {
        return;
    };
    let region = MemoryRegion {
        base: crate::mm::PhysicalAddress::new(phys),
        flags: MemFlags::READ | MemFlags::WRITE,
        memory_type: MemType::Normal(CachePolicy::WriteBack),
        size: PAGES * PAGE_SIZE,
        is_reserved: false,
        name: "paging test pool",
    };
    // SAFETY: the pages were just taken from buddy and are not mapped or
    // referenced anywhere else; this runs once from CPU0 during boot.
    // A failed seed is not fatal: the paging tests would then fail loudly
    // instead of hanging the test image before the console is up.
    unsafe {
        let _ = FirstFitFrameAllocator::instance().init(&[region]);
    }
}

/// Release a frame returned by [`alloc_frame_phys`].
///
/// # Safety
///
/// `phys` must come from [`alloc_frame_phys`] and must no longer be reachable
/// from any live page table — freeing a mapped frame hands live memory back to
/// the allocator.
pub unsafe fn free_frame_phys(phys: usize) {
    unsafe { <BuddyFrameAlloc as FrameAllocator>::free_frame(&BUDDY_FRAME_ALLOC, phys) }
}

/// The buddy order that holds `pages` 4 KiB frames.
///
/// Buddy hands out powers of two, so a request is rounded up: two pages become
/// an order-1 block of four. `None` for an empty request.
pub const fn order_for_pages(pages: usize) -> Option<usize> {
    if pages == 0 {
        return None;
    }
    Some(pages.next_power_of_two().trailing_zeros() as usize)
}

/// Allocate a zeroed, physically contiguous run of at least `pages` frames.
///
/// The block is `1 << order_for_pages(pages)` frames long, which is what a DMA
/// buffer needs: the device is programmed with one physical base address. The
/// returned address is a physical address; the caller reaches it through the
/// identity `kernel_phys_to_virt`.
pub fn alloc_pages_phys(pages: usize) -> Option<usize> {
    let order = order_for_pages(pages)?;
    let phys = BUDDY_ALLOC.alloc_pages_phys_addr(order)?;
    // Buddy recycles blocks with their previous contents. A DMA buffer must
    // start zeroed: a driver that trusts a zeroed queue descriptor would
    // otherwise follow whatever the last owner left behind.
    //
    // Writing through a physical address is sound here because the kernel runs
    // in M-mode, which is never translated, and `CONFIG_KERNEL_VIRT_OFFSET` is
    // zero, so the identity mapping applies.
    unsafe {
        core::ptr::write_bytes(phys as *mut u8, 0, PAGE_SIZE << order);
    }
    Some(phys)
}

/// Release a run obtained from [`alloc_pages_phys`].
///
/// # Safety
///
/// `phys` must come from [`alloc_pages_phys`], must not be reachable from live
/// page tables or a device, and must be released exactly once. The order is
/// recovered from buddy metadata, so a caller need not remember it.
pub unsafe fn free_pages_phys(phys: usize) {
    unsafe {
        // `None` means buddy does not own this address, which the safety
        // contract above already excludes; there is no recovery to attempt.
        let _ = BUDDY_ALLOC.free_pages_phys_addr_unknown_order(phys);
    }
}

/// Adapter that lets the shared `mm::paging` mapper draw frames from the buddy
/// allocator.
///
/// On RV64 the buddy heap owns all of DRAM, so `FirstFitFrameAllocator` is
/// never initialised there and cannot back `AddressSpace`. This type gives the
/// mapper the same buddy source through the generic [`crate::mm::paging::FrameAllocator`]
/// trait, so page-table and user-image frames stay in one pool.
#[cfg(all(paging, target_arch = "riscv64"))]
pub struct BuddyPagingAlloc;

#[cfg(all(paging, target_arch = "riscv64"))]
static BUDDY_PAGING_ALLOC: BuddyPagingAlloc = BuddyPagingAlloc;

#[cfg(all(paging, target_arch = "riscv64"))]
impl BuddyPagingAlloc {
    /// The process-wide instance; initialized together with the buddy heap.
    pub fn instance() -> &'static Self {
        &BUDDY_PAGING_ALLOC
    }
}

// SAFETY: allocation and deallocation both go through the single buddy heap,
// which serializes concurrent access internally. Frames stay disjoint because
// they come from the same pool that backs every other kernel allocation.
#[cfg(all(paging, target_arch = "riscv64"))]
unsafe impl crate::mm::paging::FrameAllocator for &'static BuddyPagingAlloc {
    fn alloc_frame(&self) -> Option<crate::mm::PhysicalAddress> {
        let frame = alloc_frame_phys();
        if frame.is_none() {
            let info = BUDDY_ALLOC.memory_info();
            log::error!(
                "buddy has no order-0 page for paging: total={} free={} used={} reserved={}",
                info.total_pages,
                info.free_pages,
                info.used_pages,
                info.reserved_pages
            );
        }
        frame.map(crate::mm::PhysicalAddress::new)
    }

    fn free_frame(
        &self,
        frame: crate::mm::PhysicalAddress,
    ) -> Result<(), crate::mm::paging::FrameDeallocationError> {
        let phys = frame.into_raw();
        if BUDDY_ALLOC.phys_to_pfn(phys).is_none() {
            return Err(crate::mm::paging::FrameDeallocationError::InvalidRange);
        }
        // SAFETY: the caller owns this live frame and releases it once; the
        // pfn round-trip was just checked to keep the buddy in range.
        unsafe { free_frame_phys(phys) };
        Ok(())
    }

    fn usage(&self) -> crate::mm::paging::FrameUsage {
        let info = BUDDY_ALLOC.memory_info();
        crate::mm::paging::FrameUsage::new(info.used_pages, info.total_pages)
    }
}

#[cfg(test)]
mod tests {
    use super::order_for_pages;
    // The kernel's test image runs its own harness (`test_runner` in lib.rs),
    // so `#[test]` must be this attribute: the builtin one pulls libtest and
    // std into a `#![no_std]` crate and collides with its `panic_handler`.
    use blueos_test_macro::test;

    #[test]
    fn order_rounds_up_to_the_next_power_of_two() {
        assert_eq!(order_for_pages(0), None);
        assert_eq!(order_for_pages(1), Some(0));
        assert_eq!(order_for_pages(2), Some(1));
        assert_eq!(order_for_pages(3), Some(2), "3 pages need a 4-page block");
        assert_eq!(order_for_pages(4), Some(2));
        assert_eq!(order_for_pages(5), Some(3));
        assert_eq!(order_for_pages(512), Some(9));
    }
}
