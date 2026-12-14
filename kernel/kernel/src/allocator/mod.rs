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

extern crate alloc;

#[cfg(all(paging, allocator_buddy, not(target_arch = "riscv64")))]
compile_error!("paging and the independent buddy physical allocator cannot manage the same RAM");

#[cfg(all(paging, not(allocator = "page_heap"), not(target_arch = "riscv64")))]
compile_error!("paging requires the page_heap allocator");
#[cfg(all(not(paging), allocator = "page_heap"))]
compile_error!("the page_heap allocator requires paging");

use crate::{
    mm::{kernel_phys_to_virt, kernel_virt_to_phys, PhysicalAddress, VirtualAddress},
    static_arc,
};
use alloc::alloc::Layout;
use core::{alloc::GlobalAlloc, ptr};

// Raw heap implementations are in the allocator_crate.
// This module only contains SpinLock wrappers and the GlobalAlloc impl.

#[cfg(paging)]
pub(crate) mod page_heap;
#[cfg(paging)]
pub use allocator_crate::page_heap::{HeapError, HeapStats};
#[cfg(allocator = "page_heap")]
pub use page_heap::PageHeap as Heap;

#[cfg(allocator_buddy)]
mod buddy;
// Physical frames for the RISC-V64 Sv39 page tables, sourced from the same
// buddy pool. Meaningful only on RV64 with the buddy backing store present;
// every other target compiles this module out.
#[cfg(all(target_arch = "riscv64", allocator_buddy))]
pub(crate) mod frame;
#[cfg(any(allocator = "tlsf", allocator = "slab", allocator = "slab_dynamic"))]
mod tlsf;
#[cfg(allocator = "tlsf")]
pub use tlsf::heap::Heap;

#[cfg(allocator = "llff")]
mod llff;
#[cfg(allocator = "llff")]
pub use llff::heap::LlffHeap as Heap;

#[cfg(allocator = "slab")]
mod slab;
#[cfg(allocator = "slab")]
use slab::heap::Heap;
#[cfg(allocator = "slab")]
pub use slab::heap::SlabHeap;

#[cfg(allocator = "slab_dynamic")]
mod slab;
#[cfg(allocator = "slab_dynamic")]
use slab::heap::DynamicSlabHeap as Heap;
#[cfg(allocator = "slab_dynamic")]
pub use slab::heap::DynamicSlabHeap;

pub use allocator_crate::MemoryInfo;

pub struct KernelAllocator;
static_arc! {
    HEAP(Heap, Heap::new()),
}

#[cfg(allocator_buddy)]
static_arc! {
    BUDDY_ALLOC(buddy::BuddyHeap, buddy::BuddyHeap::new()),
}

#[cfg(allocator_buddy)]
const BUDDY_THRESHOLD: usize = buddy::PAGE_SIZE / 2;

unsafe impl GlobalAlloc for KernelAllocator {
    // TODO: support slab requesting pages from buddy as memory pool
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        #[cfg(allocator_buddy)]
        {
            use buddy::order_of_size;
            let size = layout.size().max(layout.align());
            if size > BUDDY_THRESHOLD {
                let order = order_of_size(size);
                return BUDDY_ALLOC
                    .alloc_pages_phys_addr(order)
                    .map_or(ptr::null_mut(), |addr| {
                        kernel_phys_to_virt(PhysicalAddress::new(addr)).into_raw() as *mut u8
                    });
            }
        }
        HEAP.alloc(layout)
            .map_or(ptr::null_mut(), |ptr| ptr.as_ptr())
    }

    // TODO: support slab releasing pages back to buddy memory pool
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        #[cfg(allocator_buddy)]
        {
            use buddy::order_of_size;
            let size = layout.size().max(layout.align());
            if size > BUDDY_THRESHOLD {
                let order = order_of_size(size);
                let phys_addr = kernel_virt_to_phys(VirtualAddress::new(ptr as usize)).into_raw();
                unsafe { BUDDY_ALLOC.free_pages_phys_addr(phys_addr, order) };
                return;
            }
        }
        unsafe { HEAP.dealloc(ptr, layout) };
    }

    // TODO: support slab reallocating pages from buddy as memory pool
    unsafe fn realloc(&self, ptr: *mut u8, old_layout: Layout, new_size: usize) -> *mut u8 {
        #[cfg(allocator_buddy)]
        {
            let old_route_size = old_layout.size().max(old_layout.align());
            let new_route_size = new_size.max(old_layout.align());
            let old_is_buddy = old_route_size > BUDDY_THRESHOLD;
            let new_is_buddy = new_route_size > BUDDY_THRESHOLD;

            // Both sides stay on the small-object heap: try an in-place realloc.
            if !old_is_buddy && !new_is_buddy {
                return unsafe { HEAP.realloc(ptr, old_layout, new_size) }
                    .map_or(ptr::null_mut(), |ptr| ptr.as_ptr());
            }
            // Both sides stay in the buddy pool: reuse the block when the
            // order (and thus the page count) is unchanged.
            if old_is_buddy
                && new_is_buddy
                && buddy::order_of_size(old_route_size) == buddy::order_of_size(new_route_size)
            {
                return ptr;
            }
            // Route changed, or buddy order changed: allocate a fresh block
            // via the routed `alloc`, copy the data over, then release the
            // old block via the routed `dealloc`. `self.alloc`/`self.dealloc`
            // dispatch on the size threshold, so this covers every
            // combination without special-casing slab vs. buddy.

            let Ok(new_layout) = Layout::from_size_align(new_size, old_layout.align()) else {
                return ptr::null_mut();
            };
            let new_ptr = unsafe { self.alloc(new_layout) };
            if new_ptr.is_null() {
                return ptr::null_mut();
            }
            unsafe { ptr::copy_nonoverlapping(ptr, new_ptr, old_layout.size().min(new_size)) };
            unsafe { self.dealloc(ptr, old_layout) };
            new_ptr
        }

        #[cfg(not(allocator_buddy))]
        {
            unsafe { HEAP.realloc(ptr, old_layout, new_size) }
                .map_or(ptr::null_mut(), |ptr| ptr.as_ptr())
        }
    }
}

impl KernelAllocator {
    pub fn memory_info() -> MemoryInfo {
        HEAP.memory_info()
    }
}

/// Initialize the kernel heap.
///
/// # Buddy pairing (allocator_buddy enabled)
///
/// The buddy allocator and the small-object heap are initialized over the
/// **same** address range: buddy builds pass the board's physical DRAM range
/// and the untranslated kernel-virtual equivalent is handed to the heap.
/// Buddy owns every page in that range and is the only source of backing
/// pages, while the small-object heap uses the same window to index its
/// per-page metadata. Keeping the two windows identical guarantees that every
/// page buddy can return has an in-range metadata slot.
///
/// # FDT / DTB Note
/// The physical memory range is currently hard-coded per board via
/// `PHYS_DRAM_BASE` and `PHYS_DRAM_SIZE`. This should be replaced with
/// FDT/DTB dynamic detection in a future update.
#[cfg(any(not(paging), target_arch = "riscv64"))]
pub fn init_heap(start: *mut u8, end: *mut u8) {
    let start_addr = start as usize;
    let size = (end as usize)
        .checked_sub(start_addr)
        .filter(|size| *size != 0)
        .expect("invalid kernel heap range");

    #[cfg(allocator_buddy)]
    let start_addr = {
        let end_addr = start_addr
            .checked_add(size)
            .expect("physical DRAM range overflows usize");

        // SAFETY: The caller transfers exclusive ownership of this physical
        // DRAM range and invokes this exactly once before concurrent use.
        unsafe { BUDDY_ALLOC.init(start_addr, end_addr) };
        kernel_phys_to_virt(PhysicalAddress::new(start_addr)).into_raw()
    };

    // SAFETY: the heap receives the same range buddy owns and obtains all
    // backing pages exclusively through BUDDY_ALLOC, so every allocation is
    // addressable through the metadata window sized below.
    unsafe {
        HEAP.init(start_addr, size);
    }

    // Sv39 page-table frames come from the same buddy pool, so the hand-off
    // happens after the pool exists. Gated to RV64 + buddy; on every other
    // target this is a no-op and no page-table code is compiled in.
    #[cfg(all(target_arch = "riscv64", allocator_buddy))]
    frame::init_frame_allocator();

    // Copy-on-write refcount init: must happen before the first fork.
    #[cfg(all(target_arch = "riscv64", allocator_buddy, paging))]
    {
        crate::mm::cow::init_cow_refcounts(BUDDY_ALLOC.phys_base(), BUDDY_ALLOC.total_pages());
    }

    // Test images reuse the first-fit pool as private fixture backing; seed it
    // from buddy once the buddy heap exists. Production images never take this
    // branch.
    #[cfg(all(test, target_arch = "riscv64", allocator_buddy))]
    frame::init_fixture_frame_pool();
}

/// Initialize the demand-backed heap after the permanent kernel table is published.
#[cfg(allocator = "page_heap")]
pub(crate) fn init_paged_heap() -> Result<(), HeapError> {
    use crate::mm::kernel_space::{HEAP_END, HEAP_START};
    use allocator_crate::page_heap::{PageWindow, PAGE_SIZE};
    let base = core::ptr::NonNull::new(HEAP_START as *mut u8).ok_or(HeapError::InvalidGeometry)?;
    // SAFETY: the source reserves and maps each committed span before publication.
    let window = unsafe { PageWindow::new(base, (HEAP_END - HEAP_START) / PAGE_SIZE) }?;
    unsafe { HEAP.init(window) }
}

#[cfg(allocator = "page_heap")]
pub fn heap_stats() -> HeapStats {
    HEAP.heap_stats()
}

pub fn memory_info() -> MemoryInfo {
    KernelAllocator::memory_info()
}

/// Allocate memory on heap and returns a pointer to it.
/// If size equals zero, then null mutable raw pointer will be returned.
// TODO: Make malloc a blocking API, i.e., if the heap lock is
// acquired by another thread, current thread should be suspended.
pub fn malloc(size: usize) -> *mut u8 {
    #[cfg(allocator = "page_heap")]
    {
        HEAP.malloc(size)
    }
    #[cfg(not(allocator = "page_heap"))]
    {
        if core::intrinsics::unlikely(size == 0) {
            return ptr::null_mut();
        }
        const ALIGN: usize = core::mem::size_of::<usize>();
        let layout = Layout::from_size_align(size, ALIGN).unwrap();
        HEAP.alloc(layout)
            .map_or(ptr::null_mut(), |allocation| allocation.as_ptr())
    }
}

/// Free previously allocated memory pointed by ptr.
///
/// # Arguments
///
/// * `ptr` - A pointer pointing to the memory location to be freed.
pub fn free(ptr: *mut u8) {
    #[cfg(allocator = "page_heap")]
    {
        unsafe { HEAP.free(ptr) }
    }
    #[cfg(not(allocator = "page_heap"))]
    {
        if core::intrinsics::unlikely(ptr.is_null()) {
            return;
        }
        unsafe { HEAP.deallocate_unknown_align(ptr) };
    }
}

/// Reallocate memory pointed by ptr to have a new size.
///
/// # Arguments
///
/// * `ptr` - A pointer pointing to the memory location to be reallocated.
/// * `newsize` - The new size for the reallocated memory.
pub fn realloc(ptr: *mut u8, newsize: usize) -> *mut u8 {
    #[cfg(allocator = "page_heap")]
    {
        unsafe { HEAP.c_realloc(ptr, newsize) }
    }
    #[cfg(not(allocator = "page_heap"))]
    {
        if newsize == 0 {
            free(ptr);
            return ptr::null_mut();
        }
        if ptr.is_null() {
            return malloc(newsize);
        }
        unsafe {
            HEAP.realloc_unknown_align(ptr, newsize)
                .map_or(ptr::null_mut(), |ptr| ptr.as_ptr())
        }
    }
}

/// Resize a malloc-family heap block with a caller-specified result alignment.
/// Failure leaves the original block owned by the caller. As with realloc(),
/// ptr must be null or an exclusively owned live block from this heap.
pub fn realloc_align(ptr: *mut u8, size: usize, align: usize) -> *mut u8 {
    if Layout::from_size_align(size, align).is_err() {
        return ptr::null_mut();
    }
    if size == 0 {
        free(ptr);
        return ptr::null_mut();
    }
    let Some(old) = core::ptr::NonNull::new(ptr) else {
        return malloc_align(size, align);
    };
    // The heap reads its own metadata while holding its lock. No allocation
    // header layout or size bookkeeping is exposed to the application libc.
    let old_size = HEAP.size_of_allocation(old);
    if size <= old_size && ptr.addr().is_multiple_of(align) {
        return ptr;
    }
    let moved = malloc_align(size, align);
    if !moved.is_null() {
        unsafe { ptr::copy_nonoverlapping(ptr, moved, old_size.min(size)) };
        free(ptr);
    }
    moved
}

/// Allocates memory for an array of elements and initializes all bytes in this block to zero.
///
/// Returns a null pointer if `count * size` overflows `usize` or the
/// allocation fails.
///
/// # Arguments
///
/// * `count` - Number of elements to allocate space for.
/// * `size` - Size of each element.
pub fn calloc(count: usize, size: usize) -> *mut u8 {
    #[cfg(allocator = "page_heap")]
    {
        HEAP.calloc(count, size)
    }
    #[cfg(not(allocator = "page_heap"))]
    {
        // `count * size` may overflow `usize` (e.g. 1024 * 800000000 on 32-bit
        // targets). A wrapping product yields a bogus smaller size, silently
        // under-allocating the block the caller believes it owns. Follow the C
        // standard and report failure with a null pointer instead.
        let Some(required_size) = count.checked_mul(size) else {
            return ptr::null_mut();
        };
        const ALIGN: usize = core::mem::size_of::<usize>();
        if let Ok(layout) = Layout::from_size_align(required_size, ALIGN) {
            if let Some(alloc_ptr) = HEAP.alloc(layout) {
                unsafe { ptr::write_bytes(alloc_ptr.as_ptr(), 0, required_size) };
                alloc_ptr.as_ptr()
            } else {
                ptr::null_mut()
            }
        } else {
            ptr::null_mut()
        }
    }
}

/// Allocates aligned memory of at least the specified size.
///
/// # Arguments
///
/// * `size` - Minimum size of the memory region to allocate.
/// * `align` - Alignment requirement for the returned memory.
pub fn malloc_align(size: usize, align: usize) -> *mut u8 {
    #[cfg(allocator = "page_heap")]
    {
        HEAP.malloc_align(size, align)
    }
    #[cfg(not(allocator = "page_heap"))]
    {
        if core::intrinsics::unlikely(size == 0) {
            return ptr::null_mut();
        }

        let layout = Layout::from_size_align(size, align).unwrap();
        HEAP.alloc(layout)
            .map_or(ptr::null_mut(), |allocation| allocation.as_ptr())
    }
}

/// Deallocates memory that was allocated using `malloc_align`.
///
/// # Arguments
///
/// * `ptr` - Pointer to the memory region to deallocate.
pub fn free_align(ptr: *mut u8, align: usize) {
    #[cfg(allocator = "page_heap")]
    {
        unsafe { HEAP.free_align(ptr, align) }
    }
    #[cfg(not(allocator = "page_heap"))]
    {
        if ptr.is_null() {
            return;
        }
        unsafe {
            let layout = Layout::from_size_align_unchecked(0, align);
            HEAP.dealloc(ptr, layout);
        }
    }
}

pub(crate) fn get_max_free_block_size() -> usize {
    #[cfg(allocator = "page_heap")]
    {
        HEAP.get_max_free_block_size()
    }
    #[cfg(not(allocator = "page_heap"))]
    {
        unsafe { HEAP.get_max_free_block_size() }
    }
}

/// Returns the offset of the address within the alignment.
///
/// Equivalent to `addr % align`, but the alignment must be a power of two.
#[inline]
pub const fn align_offset(addr: usize, align: usize) -> usize {
    addr & (align - 1)
}

/// Checks whether the address has the demanded alignment.
///
/// Equivalent to `addr % align == 0`, but the alignment must be a power of two.
#[inline]
pub const fn is_aligned(addr: usize, align: usize) -> bool {
    align_offset(addr, align) == 0
}

#[cfg(allocator = "slab_dynamic")]
pub fn check_slab_memory_pressure() {
    unsafe { HEAP.check_memory_pressure() };
}

#[cfg(any(allocator = "slab", allocator = "slab_dynamic"))]
pub fn print_slab_stat() {
    unsafe { HEAP.print_slab_stat() };
}

#[cfg(allocator = "slab_dynamic")]
pub fn reclaim_page_pool() {
    unsafe { HEAP.reclaim_page_pool() };
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{alloc::Layout, boxed::Box, vec, vec::Vec};
    use blueos_test_macro::test;

    #[cfg(allocator = "page_heap")]
    #[test]
    fn paged_public_allocation_validates_inputs_and_zeroes_payload() {
        assert!(malloc(usize::MAX).is_null());
        assert!(malloc_align(64, 0).is_null());
        assert!(malloc_align(64, 3).is_null());
        assert!(calloc(0, 8).is_null());
        let ptr = calloc(7, 13);
        assert!(!ptr.is_null());
        unsafe {
            assert!(core::slice::from_raw_parts(ptr, 91)
                .iter()
                .all(|byte| *byte == 0));
            ptr.write_bytes(0xa5, 91);
        }
        let grown = realloc(ptr, 8192);
        assert!(!grown.is_null());
        unsafe {
            assert!(core::slice::from_raw_parts(grown, 91)
                .iter()
                .all(|byte| *byte == 0xa5));
        }
        assert!(realloc(grown, 0).is_null());
        let aligned = malloc_align(8192, 8192);
        assert!(!aligned.is_null());
        assert_eq!(aligned as usize % 8192, 0);
        free_align(aligned, 8192);
    }

    #[cfg(allocator = "page_heap")]
    #[test]
    fn paged_public_statistics_keep_physical_and_object_units_separate() {
        let info = memory_info();
        assert_eq!(info.total % 4096, 0);
        assert_eq!(info.used % 4096, 0);
        assert!(info.used <= info.total);
        assert!(info.max_used >= info.used);
        let heap = heap_stats();
        assert!(heap.charged_bytes <= heap.backing_bytes);
        assert_eq!(heap.backing_bytes % 4096, 0);
        // The maximum combines free slots and physical runs; concurrent frame
        // users may grow or shrink either snapshot, so no monotonicity claim.
        assert!(get_max_free_block_size() > 0);
    }

    #[cfg(not(allocator = "page_heap"))]
    #[test]
    fn max_free_block_comprehensive() {
        const SIZE: usize = 64 * 1024;

        let max_free = get_max_free_block_size();
        assert!(
            max_free > 0,
            "max free block should be positive after pool insert"
        );

        // Allocate straight from the heap rather than `Box::new([0u8; 64K])`:
        // the array literal is materialized as a stack temporary, and the
        // unittest runner only has an 8 KiB thread stack.
        let layout = Layout::from_size_align(SIZE, 1).unwrap();
        // SAFETY: `layout` has a nonzero size and the global allocator returns
        // either null or a block valid for `layout`.
        let ptr = unsafe { alloc::alloc::alloc(layout) };
        assert!(!ptr.is_null(), "64 KiB allocation should succeed");

        // The tail of the block must be usable, i.e. the whole payload was
        // really handed out. SAFETY: `ptr` points to a live `SIZE`-sized block.
        unsafe { ptr.add(SIZE - 1).write(0xA5) };
        // SAFETY: the byte written above is still owned by `ptr`.
        let tail = unsafe { ptr.add(SIZE - 1).read() };

        let after = get_max_free_block_size();
        // SAFETY: `ptr` was returned by the allocator for `layout` above and
        // has not been deallocated since.
        unsafe { alloc::alloc::dealloc(ptr, layout) };
        let restored = get_max_free_block_size();

        assert_eq!(tail, 0xA5, "the full payload must be readable and writable");
        assert!(
            after <= max_free,
            "max free block should not grow on allocation: {max_free} -> {after}"
        );
        assert!(
            restored >= after,
            "max free block should recover after dealloc: {after} -> {restored}"
        );
    }

    #[test]
    fn basic_allocation_and_deallocation() {
        // Test basic allocation and deallocation
        let mut boxed = Box::new([0u8; 1024]);

        // Write some data to verify the memory is usable
        boxed[0] = 0xAA;
        // Verify first byte is written correctly
        assert_eq!(boxed[0], 0xAAu8);
    }

    #[test]
    fn multiple_allocations() {
        // Test multiple allocations of different sizes
        let sizes = [64, 128, 256, 512];

        let mut boxes = Vec::new();
        for size in &sizes {
            let boxed = Box::new(vec![0u8; *size]);
            boxes.push(boxed);
        }

        // Boxes are automatically deallocated when they go out of scope
    }

    #[test]
    fn alignment_test() {
        // Test allocations with different alignment requirements
        // Box automatically handles alignment, but we can verify it works
        let alignments = [4, 8, 16, 32, 64, 128];

        for align in alignments {
            // Use alloc::alloc::alloc to test alignment
            let layout = Layout::from_size_align(256, align).unwrap();
            let ptr = unsafe { alloc::alloc::alloc(layout) };
            assert!(
                !ptr.is_null(),
                "allocation with align {} should succeed",
                align
            );

            // Verify alignment
            assert_eq!(
                ptr as usize % align,
                0,
                "pointer should be aligned to {} bytes",
                align
            );

            // Free the memory
            unsafe { alloc::alloc::dealloc(ptr, layout) };
        }
    }

    #[test]
    fn coalescing_test() {
        // Test that adjacent blocks can be coalesced
        // Allocate two blocks
        let boxed1 = Box::new([0u8; 1024]);
        let boxed2 = Box::new([0u8; 1024]);

        // Free both blocks (by dropping them)
        drop(boxed1);
        drop(boxed2);

        // Try to allocate a larger block that should fit after coalescing
        let _large_boxed = Box::new([0u8; 2048]);
    }

    #[test]
    fn realloc_test() {
        // Test reallocation functionality using allocator::realloc
        let initial_size = 512;
        let mut boxed = Box::new(vec![0x42u8; initial_size]);

        // Reallocate to larger size
        let new_size = 1024;
        boxed.resize(new_size, 0);

        // Verify data is preserved (at least the original part)
        assert_eq!(boxed[0], 0x42u8);

        // Reallocate to smaller size
        let smaller_size = 256;
        boxed.resize(smaller_size, 0);
    }

    #[cfg(allocator_buddy)]
    #[test]
    fn realloc_crosses_buddy_threshold() {
        let small_layout = Layout::from_size_align(2048, core::mem::size_of::<usize>()).unwrap();
        let large_layout = Layout::from_size_align(2049, core::mem::size_of::<usize>()).unwrap();

        unsafe {
            let ptr = alloc::alloc::alloc(small_layout);
            assert!(!ptr.is_null(), "small allocation should succeed");
            for offset in 0..small_layout.size() {
                ptr.add(offset).write((offset as u8).wrapping_mul(13));
            }

            let ptr = alloc::alloc::realloc(ptr, small_layout, large_layout.size());
            assert!(
                !ptr.is_null(),
                "realloc across buddy threshold should succeed"
            );
            for offset in 0..small_layout.size() {
                assert_eq!(ptr.add(offset).read(), (offset as u8).wrapping_mul(13));
            }
            ptr.add(large_layout.size() - 1).write(0xA5);
            assert_eq!(ptr.add(large_layout.size() - 1).read(), 0xA5);

            alloc::alloc::dealloc(ptr, large_layout);
        }
    }

    #[cfg(allocator_buddy)]
    #[test]
    fn realloc_shrinks_below_buddy_threshold() {
        let large_layout = Layout::from_size_align(2049, core::mem::size_of::<usize>()).unwrap();
        let small_layout = Layout::from_size_align(2048, core::mem::size_of::<usize>()).unwrap();

        unsafe {
            let ptr = alloc::alloc::alloc(large_layout);
            assert!(!ptr.is_null(), "large allocation should succeed");
            for offset in 0..small_layout.size() {
                ptr.add(offset).write((offset as u8).wrapping_mul(29));
            }

            let ptr = alloc::alloc::realloc(ptr, large_layout, small_layout.size());
            assert!(
                !ptr.is_null(),
                "realloc below buddy threshold should succeed"
            );
            for offset in 0..small_layout.size() {
                assert_eq!(ptr.add(offset).read(), (offset as u8).wrapping_mul(29));
            }
            ptr.add(small_layout.size() - 1).write(0x3C);
            assert_eq!(ptr.add(small_layout.size() - 1).read(), 0x3C);

            alloc::alloc::dealloc(ptr, small_layout);
        }
    }

    #[cfg(allocator_buddy)]
    #[test]
    fn buddy_routing_uses_both_size_and_alignment() {
        let heap_layout = Layout::from_size_align(BUDDY_THRESHOLD, 8).unwrap();
        let buddy_layout = Layout::from_size_align(BUDDY_THRESHOLD + 1, 8).unwrap();
        let aligned_layout = Layout::from_size_align(1, buddy::PAGE_SIZE).unwrap();

        unsafe {
            let heap_ptr = GlobalAlloc::alloc(&KernelAllocator, heap_layout);
            assert!(!heap_ptr.is_null());
            heap_ptr.write(0x11);
            assert_eq!(heap_ptr.read(), 0x11);

            let buddy_ptr = GlobalAlloc::alloc(&KernelAllocator, buddy_layout);
            assert!(!buddy_ptr.is_null());
            assert_eq!(buddy_ptr as usize & (buddy::PAGE_SIZE - 1), 0);
            buddy_ptr.write(0x22);
            buddy_ptr.add(buddy_layout.size() - 1).write(0x23);

            let aligned_ptr = GlobalAlloc::alloc(&KernelAllocator, aligned_layout);
            assert!(!aligned_ptr.is_null());
            assert_eq!(aligned_ptr as usize & (buddy::PAGE_SIZE - 1), 0);
            aligned_ptr.write(0x33);

            assert!((buddy_ptr as usize).abs_diff(aligned_ptr as usize) >= buddy::PAGE_SIZE);
            assert_eq!(buddy_ptr.read(), 0x22);
            assert_eq!(buddy_ptr.add(buddy_layout.size() - 1).read(), 0x23);
            assert_eq!(aligned_ptr.read(), 0x33);

            GlobalAlloc::dealloc(&KernelAllocator, aligned_ptr, aligned_layout);
            GlobalAlloc::dealloc(&KernelAllocator, buddy_ptr, buddy_layout);
            GlobalAlloc::dealloc(&KernelAllocator, heap_ptr, heap_layout);
        }
    }

    #[cfg(allocator_buddy)]
    #[test]
    fn failed_cross_threshold_realloc_keeps_old_block_valid() {
        let old_layout = Layout::from_size_align(128, core::mem::size_of::<usize>()).unwrap();
        unsafe {
            let old_ptr = GlobalAlloc::alloc(&KernelAllocator, old_layout);
            assert!(!old_ptr.is_null());
            old_ptr.write(0x6D);

            let new_ptr = GlobalAlloc::realloc(&KernelAllocator, old_ptr, old_layout, usize::MAX);
            assert!(new_ptr.is_null());
            assert_eq!(old_ptr.read(), 0x6D);

            GlobalAlloc::dealloc(&KernelAllocator, old_ptr, old_layout);
        }
    }

    #[test]
    fn fragmentation_test() {
        // Test memory fragmentation handling
        let mut boxes = Vec::new();

        // Allocate many small blocks
        for _ in 0..50 {
            let boxed = Box::new([0u8; 64]);
            boxes.push(Some(boxed));
        }

        // Free every other block to create fragmentation
        for i in (0..boxes.len()).step_by(2) {
            boxes[i] = None;
        }

        // Try to allocate a larger block
        let _large_boxed = Box::new([0u8; 512]);

        // Clean up remaining blocks
        for i in (1..boxes.len()).step_by(2) {
            boxes[i] = None;
        }
    }

    #[test]
    fn zero_sized_allocation() {
        // Test zero-sized allocation
        // Box doesn't support zero-sized arrays, so we use a unit type
        let _boxed: Box<()> = Box::new(());
        // Zero-sized allocations are handled automatically
    }

    #[test]
    fn size_of_allocation_test() {
        // Test getting the size of an allocation
        const REQUESTED_SIZE: usize = 1024;
        let boxed = Box::new([0u8; REQUESTED_SIZE]);

        // Get actual allocation size (may be larger due to alignment and overhead)
        // Note: size_of_allocation is a method on Heap, not a module function
        // We can verify the allocation worked by checking the pointer is valid
        assert_eq!(boxed.len(), REQUESTED_SIZE, "allocation should succeed");
    }

    #[test]
    fn calloc_rejects_size_overflow() {
        // Regression test for
        // https://github.com/vivoblueos/kernel/issues/313
        // `count * size` must never wrap around: on overflow calloc
        // returns null instead of a bogus smaller block.
        assert!(calloc(2, usize::MAX / 2 + 1).is_null());

        // The dangerous case on 32-bit targets: the wrapped product
        // (3 * 0x60000000 -> 0x20000000) still forms a valid layout,
        // which used to under-allocate silently.
        assert!(calloc(3, 0x6000_0000).is_null());

        // Sanity check: a normal calloc still succeeds and zeroes.
        let p = calloc(4, 8);
        assert!(!p.is_null(), "normal calloc should succeed");
        unsafe {
            for i in 0..32 {
                assert_eq!(*p.add(i), 0, "calloc memory must be zero-initialized");
            }
            free(p);
        }
    }
}
