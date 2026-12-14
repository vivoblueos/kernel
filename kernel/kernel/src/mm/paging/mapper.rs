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

//! Builds page tables using architecture-provided descriptors and frame allocation.
//!
//! Inactive tables are reclaimed on drop, including partially built trees.
//! Call `retain_tables` before installing a root in hardware. Modifying active
//! tables requires a separate TLB protocol.

use super::{FrameAllocator, PageFormat};
#[cfg(all(paging, target_arch = "riscv64"))]
use crate::mm::cow;
use crate::mm::{
    kernel_phys_to_virt, CachePolicy, MemAttribute, MemFlags, MemType, PhysicalAddress,
    VirtualAddress,
};
use alloc::vec::Vec;
use core::{marker::PhantomData, mem::size_of};

/// Initialization of newly allocated mapping backing, before publication.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FrameInit {
    /// Preserve previous contents. Initialize them before exposing to users.
    Uninitialized,
    /// Clear every backing page through its kernel direct-map alias.
    Zeroed,
}

#[must_use = "dropping an inactive mapper releases its page tables"]
pub struct PageMapper<F: FrameAllocator, P: PageFormat = crate::arch::page::PageEntry> {
    root_addr: usize,
    owns_tables: bool,
    allocator: F,
    format: PhantomData<P>,
}

impl<F: FrameAllocator, P: PageFormat> PageMapper<F, P> {
    /// Allocate and clear a new root table.
    ///
    /// # Safety
    /// P must describe the configured hardware format. Every frame returned by
    /// the allocator must be exclusively owned, writable through the kernel
    /// direct mapping, and remain valid for the lifetime of these page tables.
    pub unsafe fn create(allocator: F) -> Result<Self, &'static str> {
        if !P::PAGE_SIZE.is_power_of_two()
            || P::PAGE_SIZE < size_of::<usize>()
            || P::LEVELS == 0
            || P::PHYS_ADDR_BITS >= usize::BITS as u8
            || P::VIRT_ADDR_BITS >= usize::BITS as u8
        {
            return Err("unsupported page-table geometry");
        }
        let mut mapper = Self {
            root_addr: 0,
            owns_tables: false,
            allocator,
            format: PhantomData,
        };
        mapper.root_addr = mapper.allocate_table()?;
        mapper.owns_tables = true;
        Ok(mapper)
    }

    /// Keep the table tree permanently allocated, even when this mapper drops.
    /// Call before installing the root on any CPU. This does not manage mapped
    /// data pages; their owner must separately guarantee their lifetime.
    pub fn retain_tables(&mut self) {
        self.owns_tables = false;
    }

    pub fn root_address(&self) -> PhysicalAddress {
        PhysicalAddress::new(self.root_addr)
    }

    fn allocate_table(&mut self) -> Result<usize, &'static str> {
        let addr = self
            .allocator
            .alloc_frame()
            .ok_or("out of page-table frames")?
            .into_raw();
        if addr & (P::PAGE_SIZE - 1) != 0 || addr >= (1usize << P::PHYS_ADDR_BITS) {
            // SAFETY: the unpublished allocation has no users.
            unsafe { self.allocator.free_frame(PhysicalAddress::new(addr)) }
                .expect("failed to return an unusable page-table frame");
            return Err("invalid page-table frame");
        }
        let table = kernel_phys_to_virt(PhysicalAddress::new(addr)).into_raw() as *mut u8;
        // SAFETY: create's caller guarantees exclusive, writable backing frames.
        unsafe { table.write_bytes(0, P::PAGE_SIZE) };
        Ok(addr)
    }

    fn valid_va(addr: usize) -> bool {
        P::valid_va(addr)
    }

    /// The next-level table `entry` points at, or `None` when the descent must
    /// stop: an invalid slot, or a leaf (page/block) that maps memory itself.
    ///
    /// `table_address` alone is not enough here. It decodes the frame field of
    /// any valid entry because AArch64 pages and Sv39 leaves store their frame
    /// in the same place, so on Sv39 a 2 MiB leaf looks exactly like a table
    /// pointer and a walker that trusts it corrupts the mapping.
    fn next_table(entry: usize) -> Option<usize> {
        if P::is_leaf(entry) {
            return None;
        }
        P::table_address(entry)
    }

    fn entry_ptr(table: usize, va: usize, level: u8) -> Result<*mut usize, &'static str> {
        let index = P::get_index(va, level);
        if index >= P::PAGE_SIZE / size_of::<usize>() {
            return Err("page-table index exceeds table size");
        }
        let table = kernel_phys_to_virt(PhysicalAddress::new(table)).into_raw() as *mut usize;
        // SAFETY: the index is in bounds of a page-table frame.
        Ok(unsafe { table.add(index) })
    }

    fn leaf_entry(&self, va: usize) -> Option<usize> {
        if !Self::valid_va(va) {
            return None;
        }
        let mut table = self.root_addr;
        for level in 0..P::LEVELS {
            let entry = Self::entry_ptr(table, va, level).ok()?;
            // SAFETY: tables remain live while this mapper is borrowed.
            let entry = unsafe { entry.read() };
            if level == P::LEVELS - 1 {
                return P::is_valid(entry).then_some(entry);
            }
            // A megapage/gigapage leaf here maps the address but is not a 4 KiB
            // page this mapper hands out, so the walk ends without a leaf.
            table = Self::next_table(entry)?;
        }
        None
    }

    #[cfg(test)]
    pub(crate) fn leaf_descriptor(&self, addr: usize) -> Option<usize> {
        self.leaf_entry(addr)
    }

    /// Translate a mapped address, including its offset within the page.
    pub fn translate(&self, addr: usize) -> Option<PhysicalAddress> {
        let frame = P::table_address(self.leaf_entry(addr)?)?;
        Some(PhysicalAddress::new(frame + (addr & (P::PAGE_SIZE - 1))))
    }

    fn leaf_slot(&mut self, va: usize) -> Result<*mut usize, &'static str> {
        let mut table = self.root_addr;
        for level in 0..P::LEVELS - 1 {
            let slot = Self::entry_ptr(table, va, level)?;
            // SAFETY: this mapper exclusively builds inactive tables.
            let entry = unsafe { slot.read() };
            table = if !P::is_valid(entry) {
                let next = self.allocate_table()?;
                unsafe { slot.write(P::table_descriptor(next)) };
                next
            } else {
                // A leaf at an intermediate level already backs this address
                // with a larger granule; the 4 KiB leaf this call is preparing
                // would conflict with it.
                Self::next_table(entry).ok_or("mapping conflicts with a block descriptor")?
            };
        }
        Self::entry_ptr(table, va, P::LEVELS - 1)
    }

    /// Allocate the intermediate tables for a virtual range before assigning
    /// backing pages. Existing leaf entries are left unchanged. This lets a
    /// caller consume the remaining frames without starving table allocation.
    pub fn prepare_range(&mut self, virt: VirtualAddress, len: usize) -> Result<(), &'static str> {
        if len == 0 {
            return Ok(());
        }
        if (virt.into_raw() | len) & (P::PAGE_SIZE - 1) != 0 {
            return Err("mapping range must be page aligned");
        }
        let end = virt
            .into_raw()
            .checked_add(len)
            .ok_or("virtual mapping range overflow")?;
        if !Self::valid_va(virt.into_raw())
            || !Self::valid_va(end - 1)
            || (virt.into_raw() >> P::VA_WINDOW_BITS) != ((end - 1) >> P::VA_WINDOW_BITS)
        {
            return Err("mapping range exceeds address space");
        }
        let span = P::PAGE_SIZE
            .checked_mul(P::PAGE_SIZE / size_of::<usize>())
            .ok_or("page-table span overflow")?;
        let mut addr = virt.into_raw();
        while addr < end {
            self.leaf_slot(addr)?;
            addr += (span - (addr & (span - 1))).min(end - addr);
        }
        Ok(())
    }

    fn existing_slot(&self, va: usize) -> Option<*mut usize> {
        let mut table = self.root_addr;
        for level in 0..P::LEVELS - 1 {
            let slot = Self::entry_ptr(table, va, level).ok()?;
            table = Self::next_table(unsafe { slot.read() })?;
        }
        Self::entry_ptr(table, va, P::LEVELS - 1).ok()
    }

    /// Decode the backing PFN of a leaf slot: a live descriptor decodes via
    /// [`PageFormat::table_address`]; a retired leaf (valid bit clear, kept by
    /// the NONE reprotect or `release_owned_range` as a no-allocation ledger)
    /// stores the bare, page-aligned PFN itself. Frame 0 is never allocated, so
    /// a zero entry still reads as "no mapping".
    fn recover_pfn(entry: usize) -> Option<usize> {
        P::table_address(entry)
            .or_else(|| (entry != 0 && entry & (P::PAGE_SIZE - 1) == 0).then_some(entry))
    }

    /// Back an exclusively reserved VA range with individually owned frames.
    /// Mapping attributes, backing initialization and translation synchronization
    /// are supplied by the caller. Failure restores an unmapped range.
    ///
    /// # Safety
    /// Caller serializes all walks/updates, owns the VA reservation, and ensures
    /// the range has no users until success. Uninitialized backing must be fully
    /// initialized before exposing it to users. Attributes must be compatible
    /// with the backing RAM and its kernel direct-map alias.
    ///
    /// `synchronize` must publish table writes and complete invalidation of all
    /// relevant translations and walk caches before returning, and must not
    /// unwind. It may be a no-op only for tables never installed on any CPU.
    /// The callback is also used during rollback, before frames are released.
    pub(crate) unsafe fn map_owned_range(
        &mut self,
        virt: VirtualAddress,
        len: usize,
        attributes: MemAttribute,
        init: FrameInit,
        mut synchronize: impl FnMut(),
    ) -> Result<(), &'static str> {
        Self::validate_attributes(attributes)?;
        let start = virt.into_raw();
        let end = start.checked_add(len).ok_or("owned mapping overflow")?;
        if len == 0 || (start | len) & (P::PAGE_SIZE - 1) != 0 {
            return Err("invalid owned range");
        }
        // Rollback walks raw table indices, so reject invalid address aliases
        // before entering a path that can release any existing table entries.
        if !Self::valid_va(start)
            || !Self::valid_va(end - 1)
            || (start >> P::VA_WINDOW_BITS) != ((end - 1) >> P::VA_WINDOW_BITS)
        {
            return Err("mapping range exceeds address space");
        }
        for va in (start..end).step_by(P::PAGE_SIZE) {
            if self.leaf_entry(va).is_some() {
                return Err("owned range already mapped");
            }
        }
        let result = (|| {
            unsafe { self.prepare_range(virt, len) }?;
            for va in (start..end).step_by(P::PAGE_SIZE) {
                let frame = self
                    .allocator
                    .alloc_frame()
                    .ok_or("out of backing frames")?;
                if init == FrameInit::Zeroed {
                    let ptr = kernel_phys_to_virt(frame).into_raw() as *mut u8;
                    unsafe {
                        ptr.write_bytes(0, P::PAGE_SIZE);
                    }
                }
                if let Err(e) = unsafe {
                    self.map_range(VirtualAddress::new(va), frame, P::PAGE_SIZE, attributes)
                } {
                    unsafe {
                        self.allocator
                            .free_frame(frame)
                            .expect("return unpublished frame");
                    }
                    return Err(e);
                }
            }
            Ok(())
        })();
        if result.is_err() {
            unsafe {
                self.release_owned_range(virt, len, &mut synchronize);
            }
        } else {
            synchronize();
        }
        result
    }

    /// Allocate fresh backing for `virt` and copy `len` bytes page-by-page from
    /// `src_mapper`'s backing, mapping each new frame with `attributes`.
    ///
    /// # Safety
    /// The caller exclusively owns the destination range in this mapper and
    /// serializes the source mapper (it must not change concurrently). `src_mapper`
    /// must remain live for the duration. The destination table must be inactive.
    pub(crate) unsafe fn duplicate_owned_range(
        &mut self,
        src_mapper: &PageMapper<F, P>,
        virt: VirtualAddress,
        len: usize,
        mut synchronize: impl FnMut(),
    ) -> Result<(), &'static str> {
        let start = virt.into_raw();
        let end = start.checked_add(len).ok_or("owned mapping overflow")?;
        if len == 0 || (start | len) & (P::PAGE_SIZE - 1) != 0 {
            return Err("invalid owned range");
        }
        if !Self::valid_va(start)
            || !Self::valid_va(end - 1)
            || (start >> P::VA_WINDOW_BITS) != ((end - 1) >> P::VA_WINDOW_BITS)
        {
            return Err("mapping range exceeds address space");
        }
        let mut pending = Vec::new();
        for va in (start..end).step_by(P::PAGE_SIZE) {
            if self.leaf_entry(va).is_some() {
                return Err("owned range already mapped");
            }
            let src_entry = src_mapper
                .leaf_entry(va)
                .ok_or("source range is not fully populated")?;
            // The VMA records the reservation's initial flags only. Loader
            // segments are reprotected afterwards, so derive each destination
            // page's permissions from the live source PTE; using the VMA flags
            // here would silently turn an RX code page into RW and crash the
            // child's first instruction fetch.
            let flags = P::entry_flags(src_entry);
            if !flags.intersects(MemFlags::READ | MemFlags::WRITE | MemFlags::EXECUTE) {
                return Err("source page has no accessible mapping");
            }
            let attributes = MemAttribute {
                flags,
                memory_type: MemType::Normal(CachePolicy::WriteBack),
            };
            let src_phys = src_mapper
                .translate(va)
                .ok_or("source page disappeared during clone")?;
            pending.push((va, src_phys, attributes));
        }
        let result = (|| {
            unsafe { self.prepare_range(virt, len) }?;
            for (va, src_phys, attributes) in pending {
                // Copy-on-write: for RV64 fork, every page that has a writable
                // source is write-protected in the child (and the parent is
                // similarly re-protected in `AddressSpace::duplicate_from`
                // before this function is called). Pages that already lack
                // WRITE keep their exact attributes — code pages stay RX, etc.
                #[cfg(all(paging, target_arch = "riscv64"))]
                let cow_attr = MemAttribute {
                    flags: attributes.flags - MemFlags::WRITE,
                    memory_type: attributes.memory_type,
                };
                // Non-RV64 paths keep the original deep-copy semantics exactly.
                #[cfg(not(all(paging, target_arch = "riscv64")))]
                let cow_attr = attributes;

                // All architectures except RV64 still alloc+copy here. RV64
                // shares the source PFN directly — no new frame, no memcpy.
                #[cfg(all(paging, target_arch = "riscv64"))]
                {
                    unsafe {
                        self.map_range(VirtualAddress::new(va), src_phys, P::PAGE_SIZE, cow_attr)?;
                    }
                    // `share_frame` counts the child's new reference and reports
                    // whether the frame was already tracked. An untracked frame
                    // reads as refcount 0, which `cow` defines as "exclusive, one
                    // implicit referrer" — so on the first share the parent's
                    // reference has to be counted as well, otherwise two sharers
                    // share one count and whichever side releases first hands the
                    // frame back to buddy while the other keeps a live PTE into
                    // it. That UAF only surfaces later, as corruption in an
                    // unrelated allocation (e.g. a TinyArc whose rc already reads
                    // 0). Once the frame is tracked every sharer is counted
                    // individually, so later forks only add the child.
                    if !cow::share_frame(src_phys.into_raw()) {
                        cow::share_frame(src_phys.into_raw());
                    }
                }
                #[cfg(not(all(paging, target_arch = "riscv64")))]
                {
                    let frame = self
                        .allocator
                        .alloc_frame()
                        .ok_or("out of backing frames")?;
                    let src = kernel_phys_to_virt(src_phys).into_raw() as *const u8;
                    let dst = kernel_phys_to_virt(frame).into_raw() as *mut u8;
                    unsafe { core::ptr::copy_nonoverlapping(src, dst, P::PAGE_SIZE) };
                    if let Err(e) = unsafe {
                        self.map_range(VirtualAddress::new(va), frame, P::PAGE_SIZE, cow_attr)
                    } {
                        unsafe {
                            self.allocator
                                .free_frame(frame)
                                .expect("return unpublished frame");
                        }
                        return Err(e);
                    }
                }
            }
            Ok(())
        })();
        if result.is_err() {
            unsafe {
                self.release_owned_range(virt, len, &mut synchronize);
            }
        } else {
            synchronize();
        }
        result
    }

    /// Revoke an owned range, synchronize CPUs, then release data/table frames.
    /// Invalid leaf descriptors temporarily retain PFNs as a no-allocation
    /// retirement ledger; the caller's mapping lock excludes software walkers.
    ///
    /// # Safety
    /// The caller exclusively owns the range and its backing, has stopped all
    /// users and serializes walks/updates. No unrelated mapping may lie inside.
    /// The range must be nonempty, page aligned and valid for this format.
    /// `synchronize` has the same requirements as in `map_owned_range`; it is
    /// called before releasing data frames and again before releasing retired
    /// tables, if any. It must invalidate intermediate walk caches as well.
    pub(crate) unsafe fn release_owned_range(
        &mut self,
        virt: VirtualAddress,
        len: usize,
        mut synchronize: impl FnMut(),
    ) {
        let start = virt.into_raw();
        let end = start.checked_add(len).expect("owned range overflow");
        for va in (start..end).step_by(P::PAGE_SIZE) {
            if let Some(slot) = self.existing_slot(va) {
                let entry = unsafe { slot.read() };
                if P::is_valid(entry) {
                    unsafe {
                        slot.write(entry & !1);
                    }
                }
            }
        }
        synchronize();
        for va in (start..end).step_by(P::PAGE_SIZE) {
            if let Some(slot) = self.existing_slot(va) {
                let entry = unsafe { slot.read() };
                if entry & 0b11 == 0b10 {
                    let frame = P::table_address(entry | 1).expect("retired page descriptor");
                    // Copy-on-write: decrement the frame refcount.  If it's
                    // still shared, skip the buddy free — some sibling address
                    // space still has a PTE pointing at this PFN.
                    let should_free = {
                        #[cfg(all(paging, target_arch = "riscv64"))]
                        {
                            cow::drop_frame_ref(frame)
                        }
                        #[cfg(not(all(paging, target_arch = "riscv64")))]
                        {
                            true
                        }
                    };
                    unsafe {
                        slot.write(0);
                    }
                    if should_free {
                        unsafe {
                            self.allocator
                                .free_frame(PhysicalAddress::new(frame))
                                .expect("release owned backing");
                        }
                    }
                }
            }
        }
        // Disconnect empty tables but keep their storage until walk-cache
        // invalidation completes. The retired page's first word stores a PFN
        // link with invalid descriptor bits, never a writable live mapping.
        let mut retired = 0;
        let span = P::PAGE_SIZE * (P::PAGE_SIZE / size_of::<usize>());
        let mut va = start;
        while va < end {
            unsafe {
                self.prune_empty_path(va, &mut retired);
            }
            va += (span - (va & (span - 1))).min(end - va);
        }
        if retired != 0 {
            synchronize();
            while retired != 0 {
                let frame = retired;
                retired = unsafe {
                    (kernel_phys_to_virt(PhysicalAddress::new(frame)).into_raw() as *const usize)
                        .read()
                };
                unsafe {
                    self.allocator
                        .free_frame(PhysicalAddress::new(frame))
                        .expect("release empty owned table");
                }
            }
        }
    }

    unsafe fn prune_empty_path(&mut self, va: usize, retired: &mut usize) {
        assert!(P::LEVELS <= 4);
        let mut tables = [0usize; 4];
        let mut slots = [core::ptr::null_mut::<usize>(); 4];
        tables[0] = self.root_addr;
        let mut depth = 0;
        for level in 0..P::LEVELS - 1 {
            let slot = Self::entry_ptr(tables[level as usize], va, level).unwrap();
            let Some(child) = P::table_address(unsafe { slot.read() }) else {
                break;
            };
            slots[level as usize] = slot;
            tables[level as usize + 1] = child;
            depth = level as usize + 1;
        }
        for level in (1..=depth).rev() {
            let ptr =
                kernel_phys_to_virt(PhysicalAddress::new(tables[level])).into_raw() as *mut usize;
            let nonempty = unsafe {
                core::slice::from_raw_parts(ptr, P::PAGE_SIZE / size_of::<usize>())
                    .iter()
                    .any(|e| *e != 0)
            };
            if nonempty {
                break;
            }
            unsafe {
                slots[level - 1].write(0);
                ptr.write(*retired);
            }
            *retired = tables[level];
        }
    }

    /// Rewrite the access attributes of an already-backed leaf range, without
    /// allocating or freeing any frame or changing table structure.
    ///
    /// The range is byte granular; permissions apply at page granularity to
    /// every page `[virt, virt+len)` overlaps, matching how a real MMU can only
    /// narrow access per page. Each overlapping leaf keeps its backing PFN; only
    /// its descriptor bits change. A `NONE` attribute (no
    /// READ/WRITE/EXECUTE) clears the valid bit but retains the PFN, mirroring
    /// how [`Self::release_owned_range`] retires a leaf, so a later non-NONE
    /// reprotect restores access in place. Leaves with no backing slot at all
    /// (never mapped or already pruned) cause an error before any descriptor is
    /// written.
    ///
    /// # Safety
    /// The caller exclusively owns the range, serializes all walks/updates, and
    /// guarantees every overlapping page is backed by a live or retired leaf of
    /// this format.
    /// `synchronize` has the same requirements as in [`Self::map_owned_range`]:
    /// it must publish table writes and complete invalidation of all relevant
    /// translations and walk caches before returning, and must not unwind.
    pub(crate) unsafe fn reprotect_range(
        &mut self,
        virt: VirtualAddress,
        len: usize,
        attributes: MemAttribute,
        mut synchronize: impl FnMut(),
    ) -> Result<(), &'static str> {
        // NONE (no READ/WRITE/EXECUTE) is the legitimate revoke-access case
        // requested by the loader's whole-range `set_permissions(.., NONE)` step
        // before it narrows per-segment access. The full `validate_attributes`
        // requires READ, which would reject NONE; only enforce the exclusions
        // that matter here — W|X is rejected, device memory is never executable.
        // Those are vacuous for NONE (no X bit set), so NONE always passes.
        let has_access = attributes
            .flags
            .intersects(MemFlags::READ | MemFlags::WRITE | MemFlags::EXECUTE);
        if has_access {
            Self::validate_attributes(attributes)?;
        } else if matches!(attributes.memory_type, MemType::Device)
            && attributes.flags.contains(MemFlags::EXECUTE)
        {
            return Err("device memory cannot be executable");
        }
        let start = virt.into_raw();
        let end = start.checked_add(len).ok_or("reprotect range overflow")?;
        if len == 0 {
            return Ok(());
        }
        if !Self::valid_va(start)
            || !Self::valid_va(end - 1)
            || (start >> P::VA_WINDOW_BITS) != ((end - 1) >> P::VA_WINDOW_BITS)
        {
            return Err("reprotect range exceeds address space");
        }
        // Walk the covered pages, not the raw range: an unaligned start would
        // otherwise step over a page crossing (e.g. [0x...044, 0x...0a8) must
        // touch both pages it overlaps).
        let first = start & !(P::PAGE_SIZE - 1);
        let last = (end - 1) & !(P::PAGE_SIZE - 1);
        // Recover the backing PFNs before mutating, so a missing slot fails the
        // whole operation without partial rewrites. A valid leaf carries its
        // PFN directly; a retired leaf (valid bit clear, bare PFN retained by
        // the NONE reprotect or release_owned_range) is the page-aligned PFN
        // itself and decodes without any descriptor bits.
        for va in (first..=last).step_by(P::PAGE_SIZE) {
            let slot = self.existing_slot(va).ok_or("no mapping to reprotect")?;
            let entry = unsafe { slot.read() };
            Self::recover_pfn(entry).ok_or("reprotect target is not a leaf mapping")?;
        }
        // A NONE attribute (no READ/WRITE/EXECUTE) writes the bare PFN: the
        // valid bit stays clear but the PFN is retained, so a later
        // non-NONE reprotect restores access in place without allocation.
        // Anything else builds the full descriptor via get_translate.
        for va in (first..=last).step_by(P::PAGE_SIZE) {
            let slot = self.existing_slot(va).ok_or("no mapping to reprotect")?;
            let entry = unsafe { slot.read() };
            let pfn = Self::recover_pfn(entry).ok_or("reprotect target is not a leaf mapping")?;
            let new_desc = if has_access {
                P::get_translate(pfn, attributes, false)
            } else {
                pfn
            };
            unsafe {
                slot.write(new_desc);
            }
        }
        synchronize();
        Ok(())
    }

    fn validate_attributes(attributes: MemAttribute) -> Result<(), &'static str> {
        if attributes
            .flags
            .contains(MemFlags::WRITE | MemFlags::EXECUTE)
        {
            return Err("writable executable mappings are not supported");
        }
        if !attributes.flags.contains(MemFlags::READ)
            || (matches!(attributes.memory_type, MemType::Device)
                && attributes.flags.contains(MemFlags::EXECUTE))
        {
            return Err("mapping must be readable and device memory cannot be executable");
        }
        Ok(())
    }

    /// Map an aligned range in an inactive table. Existing mappings are rejected.
    /// On allocation failure, some of the range may already have been mapped;
    /// the caller must discard the table rather than install a partial layout.
    pub fn map_range(
        &mut self,
        virt: VirtualAddress,
        phys: PhysicalAddress,
        len: usize,
        attributes: MemAttribute,
    ) -> Result<(), &'static str> {
        Self::validate_attributes(attributes)?;
        if len == 0 {
            return Ok(());
        }
        if (virt.into_raw() | phys.into_raw() | len) & (P::PAGE_SIZE - 1) != 0 {
            return Err("mapping range must be page aligned");
        }
        let end = virt
            .into_raw()
            .checked_add(len)
            .ok_or("virtual mapping range overflow")?;
        let phys_end = phys
            .into_raw()
            .checked_add(len)
            .ok_or("physical mapping range overflow")?;
        if !Self::valid_va(virt.into_raw())
            || !Self::valid_va(end - 1)
            || (virt.into_raw() >> P::VA_WINDOW_BITS) != ((end - 1) >> P::VA_WINDOW_BITS)
            || phys_end > (1usize << P::PHYS_ADDR_BITS)
        {
            return Err("mapping range exceeds address space");
        }
        for addr in (virt.into_raw()..end).step_by(P::PAGE_SIZE) {
            if self.leaf_entry(addr).is_some() {
                return Err("virtual page is already mapped");
            }
        }
        for offset in (0..len).step_by(P::PAGE_SIZE) {
            let slot = self.leaf_slot(virt.into_raw() + offset)?;
            unsafe {
                slot.write(P::get_translate(
                    phys.into_raw() + offset,
                    attributes,
                    false,
                ))
            };
        }
        Ok(())
    }
}

impl<F: FrameAllocator, P: PageFormat> Drop for PageMapper<F, P> {
    fn drop(&mut self) {
        if self.owns_tables {
            // SAFETY: these tables have not been published to hardware. Only
            // child tables are released; leaf backing belongs to the caller.
            unsafe { self.release_table(self.root_addr, 0) };
        }
    }
}

impl<F: FrameAllocator, P: PageFormat> PageMapper<F, P> {
    unsafe fn release_table(&mut self, table: usize, level: u8) {
        if level + 1 < P::LEVELS {
            let entries =
                kernel_phys_to_virt(PhysicalAddress::new(table)).into_raw() as *const usize;
            for index in 0..P::PAGE_SIZE / size_of::<usize>() {
                // Only descend into next-level tables. A leaf at this level
                // (an AArch64 block or an Sv39 megapage) maps data, and the
                // frame it names is not a table: recursing into it would free
                // whatever its contents happen to look like.
                if let Some(child) = Self::next_table(unsafe { entries.add(index).read() }) {
                    unsafe { self.release_table(child, level + 1) };
                }
            }
        }
        unsafe { self.allocator.free_frame(PhysicalAddress::new(table)) }
            .expect("invalid page-table frame during cleanup");
    }
}
