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

use super::{
    first_fit::{FirstFitFrameAllocator, OwnedFrame},
    FrameAllocator, PageFormat,
};
use crate::mm::{
    kernel_phys_to_virt, MemAttribute, MemFlags, MemType, PhysicalAddress, VirtualAddress,
};
use core::{marker::PhantomData, mem::size_of, ops::Range};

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
    /// A retained tree keeps its managed references until explicit unmap.
    /// The owner of borrowed data must independently guarantee its lifetime.
    pub fn retain_tables(&mut self) {
        self.owns_tables = false;
    }

    pub(crate) fn allocator(&self) -> &F {
        &self.allocator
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
        let mask = (1usize << P::VIRT_ADDR_BITS) - 1;
        addr <= mask || addr >= !mask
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
            table = P::table_address(entry)?;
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

    /// Find a run of managed pages, including inaccessible backing, in a
    /// page-aligned interval. Stop at a leaf table boundary so the caller can modify or free that table before
    /// resuming at the returned end. Missing subtrees are skipped in one step.
    pub(crate) fn next_managed_range(&self, range: Range<usize>) -> Option<Range<usize>> {
        debug_assert!(range.start.is_multiple_of(P::PAGE_SIZE));
        debug_assert!(range.end.is_multiple_of(P::PAGE_SIZE));
        let mut va = range.start;
        let leaf = P::LEVELS - 1;
        'walk: while va < range.end {
            let mut table = self.root_addr;
            for level in 0..leaf {
                let slot = Self::entry_ptr(table, va, level).expect("valid table index");
                // SAFETY: the mapper borrow keeps the table live during the walk.
                let Some(child) = P::table_address(unsafe { slot.read() }) else {
                    let span = 1usize << P::level_shift(level);
                    va += (span - va % span).min(range.end - va);
                    continue 'walk;
                };
                table = child;
            }
            let mut start = None;
            loop {
                let slot = Self::entry_ptr(table, va, leaf).expect("valid leaf index");
                // SAFETY: this slot belongs to the current live leaf table.
                if unsafe { slot.read() } & P::MANAGED != 0 {
                    start.get_or_insert(va);
                } else if start.is_some() {
                    break;
                }
                va += P::PAGE_SIZE;
                if va == range.end || P::get_index(va, leaf) == 0 {
                    break;
                }
            }
            if let Some(start) = start {
                return Some(start..va);
            }
        }
        None
    }

    fn leaf_slot(&mut self, va: usize) -> Result<*mut usize, &'static str> {
        let mut table = self.root_addr;
        for level in 0..P::LEVELS - 1 {
            let slot = Self::entry_ptr(table, va, level)?;
            // SAFETY: this mapper exclusively builds inactive tables.
            let entry = unsafe { slot.read() };
            table = if !P::is_valid(entry) {
                let next = self.allocate_table()?;
                crate::arch::mmu::publish_frame_contents();
                unsafe { slot.write_volatile(P::table_descriptor(next)) };
                next
            } else {
                P::table_address(entry).ok_or("mapping conflicts with a block descriptor")?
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
            || (virt.into_raw() >> P::VIRT_ADDR_BITS) != ((end - 1) >> P::VIRT_ADDR_BITS)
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
            table = P::table_address(unsafe { slot.read() })?;
        }
        Self::entry_ptr(table, va, P::LEVELS - 1).ok()
    }

    // Clearing VALID retains the complete leaf, including its ownership
    // bit. A zero slot has no backing and cannot be reprotected.
    fn recover_pfn(entry: usize) -> Option<usize> {
        P::table_address(entry | 1)
    }

    fn occupied(&self, va: usize) -> bool {
        self.existing_slot(va)
            .is_some_and(|slot| unsafe { slot.read() != 0 })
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
            || (start >> P::VIRT_ADDR_BITS) != ((end - 1) >> P::VIRT_ADDR_BITS)
        {
            return Err("mapping range exceeds address space");
        }
        for va in (start..end).step_by(P::PAGE_SIZE) {
            if self.occupied(va) {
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
                    self.map_range_inner(
                        VirtualAddress::new(va),
                        frame,
                        P::PAGE_SIZE,
                        attributes,
                        P::MANAGED,
                    )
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

    /// Share already populated backing pages with another address space.
    /// The caller must make writable mappings read-only in both spaces.
    pub(crate) unsafe fn duplicate_shared_range(
        &mut self,
        src_mapper: &PageMapper<F, P>,
        virt: VirtualAddress,
        len: usize,
        attributes: MemAttribute,
        mut synchronize: impl FnMut(),
    ) -> Result<(), &'static str> {
        let start = virt.into_raw();
        let end = start.checked_add(len).ok_or("shared mapping overflow")?;
        if len == 0 || (start | len) & (P::PAGE_SIZE - 1) != 0 {
            return Err("invalid shared range");
        }
        unsafe { self.prepare_range(virt, len) }?;
        let mut mapped = 0;
        for va in (start..end).step_by(P::PAGE_SIZE) {
            let phys = src_mapper.translate(va).ok_or("source page is unmapped")?;
            self.allocator
                .retain_frame(PhysicalAddress::new(phys.into_raw() & !(P::PAGE_SIZE - 1)))
                .map_err(|_| "cannot retain source frame")?;
            if unsafe {
                self.map_range_inner(
                    VirtualAddress::new(va),
                    PhysicalAddress::new(phys.into_raw() & !(P::PAGE_SIZE - 1)),
                    P::PAGE_SIZE,
                    attributes,
                    P::MANAGED,
                )
            }
            .is_err()
            {
                unsafe {
                    self.allocator
                        .free_frame(PhysicalAddress::new(phys.into_raw() & !(P::PAGE_SIZE - 1)))
                        .expect("release failed shared mapping")
                };
                break;
            }
            mapped += 1;
        }
        if mapped != len / P::PAGE_SIZE {
            if mapped != 0 {
                unsafe { self.release_owned_range(virt, mapped * P::PAGE_SIZE, &mut synchronize) };
            }
            return Err("failed to share range");
        }
        synchronize();
        Ok(())
    }

    /// Replace one shared read-only mapping with a private writable copy.
    pub(crate) unsafe fn copy_on_write(
        &mut self,
        virt: VirtualAddress,
        attributes: MemAttribute,
        mut synchronize: impl FnMut(),
    ) -> Result<(), &'static str> {
        let va = virt.into_raw() & !(P::PAGE_SIZE - 1);
        let old = self.translate(va).ok_or("COW page is unmapped")?;
        let old_frame = PhysicalAddress::new(old.into_raw() & !(P::PAGE_SIZE - 1));
        let new_frame = self
            .allocator
            .alloc_frame()
            .ok_or("out of frames for COW")?;
        let src = kernel_phys_to_virt(old_frame).into_raw() as *const u8;
        let dst = kernel_phys_to_virt(new_frame).into_raw() as *mut u8;
        unsafe { core::ptr::copy_nonoverlapping(src, dst, P::PAGE_SIZE) };
        let slot = self.existing_slot(va).ok_or("COW leaf missing")?;
        unsafe {
            slot.write_volatile(
                P::get_translate(new_frame.into_raw(), attributes, false) | P::MANAGED,
            )
        };
        synchronize();
        unsafe { self.allocator.free_frame(old_frame) }.expect("release shared COW frame");
        Ok(())
    }

    /// Revoke an owned range, synchronize CPUs, then release data/table frames.
    /// Invalid leaves keep their PFNs and ownership until synchronization.
    /// The caller's mapping lock excludes software walkers.
    ///
    /// # Safety
    /// The caller controls the range and backing, has stopped all users and
    /// serializes walks/updates. No unrelated mapping may lie inside.
    /// The range must be nonempty, page aligned and valid for this format.
    /// `synchronize` must publish descriptor changes and invalidate translations
    /// and intermediate walk caches before data frames and then retired tables
    /// are released. It must not unwind. It may be a no-op for a never-installed
    /// table or during final teardown after all CPUs have switched away and
    /// completed invalidation, provided the table cannot be activated again.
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
                if entry & P::MANAGED != 0 && P::is_valid(entry) {
                    unsafe {
                        slot.write_volatile(entry & !1);
                    }
                }
            }
        }
        synchronize();
        for va in (start..end).step_by(P::PAGE_SIZE) {
            if let Some(slot) = self.existing_slot(va) {
                let entry = unsafe { slot.read() };
                if entry & P::MANAGED != 0 {
                    let frame = Self::recover_pfn(entry).expect("retired page descriptor");
                    unsafe {
                        slot.write(0);
                        self.allocator
                            .free_frame(PhysicalAddress::new(frame))
                            .expect("release owned backing");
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
            || (start >> P::VIRT_ADDR_BITS) != ((end - 1) >> P::VIRT_ADDR_BITS)
        {
            return Err("reprotect range exceeds address space");
        }
        // Walk the covered pages, not the raw range: an unaligned start would
        // otherwise step over a page crossing (e.g. [0x...044, 0x...0a8) must
        // touch both pages it overlaps).
        let first = start & !(P::PAGE_SIZE - 1);
        let last = (end - 1) & !(P::PAGE_SIZE - 1);
        // Check the whole range before changing any leaf.
        for va in (first..=last).step_by(P::PAGE_SIZE) {
            let slot = self.existing_slot(va).ok_or("no mapping to reprotect")?;
            let entry = unsafe { slot.read() };
            Self::recover_pfn(entry).ok_or("reprotect target is not a leaf mapping")?;
        }
        for va in (first..=last).step_by(P::PAGE_SIZE) {
            let slot = self.existing_slot(va).expect("validated leaf");
            let entry = unsafe { slot.read() };
            let new_desc = if has_access {
                let pfn = Self::recover_pfn(entry).expect("validated backing");
                P::get_translate(pfn, attributes, false) | (entry & P::MANAGED)
            } else {
                entry & !1
            };
            unsafe { slot.write_volatile(new_desc) };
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

    /// Map borrowed backing in an inactive table. The caller retains the
    /// reference and must keep it alive until the mapping is retired.
    /// On allocation failure, some of the range may already have been mapped;
    /// the caller must discard the table rather than install a partial layout.
    pub fn map_range(
        &mut self,
        virt: VirtualAddress,
        phys: PhysicalAddress,
        len: usize,
        attributes: MemAttribute,
    ) -> Result<(), &'static str> {
        self.map_range_inner(virt, phys, len, attributes, 0)
    }

    fn map_range_inner(
        &mut self,
        virt: VirtualAddress,
        phys: PhysicalAddress,
        len: usize,
        attributes: MemAttribute,
        tags: usize,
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
            || (virt.into_raw() >> P::VIRT_ADDR_BITS) != ((end - 1) >> P::VIRT_ADDR_BITS)
            || phys_end > (1usize << P::PHYS_ADDR_BITS)
        {
            return Err("mapping range exceeds address space");
        }
        for addr in (virt.into_raw()..end).step_by(P::PAGE_SIZE) {
            if self.occupied(addr) {
                return Err("virtual page is already mapped");
            }
        }
        crate::arch::mmu::publish_frame_contents();
        for offset in (0..len).step_by(P::PAGE_SIZE) {
            let slot = self.leaf_slot(virt.into_raw() + offset)?;
            unsafe {
                slot.write_volatile(
                    P::get_translate(phys.into_raw() + offset, attributes, false) | tags,
                )
            };
        }
        Ok(())
    }
}

impl PageMapper<&FirstFitFrameAllocator> {
    /// Consume exactly one initialized frame from the same allocator.
    /// As with map_range, the caller must synchronize an active table.
    pub(crate) fn map_owned_frame(
        &mut self,
        va: VirtualAddress,
        frame: OwnedFrame<'_>,
        attributes: MemAttribute,
    ) -> Result<(), &'static str> {
        #[cfg(test)]
        if !frame.belongs_to(self.allocator) {
            return Err("frame belongs to another test allocator");
        }
        type Format = crate::arch::page::PageEntry;
        self.map_range_inner(
            va,
            frame.address(),
            Format::PAGE_SIZE,
            attributes,
            Format::MANAGED,
        )?;
        let _ = frame.into_raw();
        Ok(())
    }
}

impl<F: FrameAllocator, P: PageFormat> Drop for PageMapper<F, P> {
    fn drop(&mut self) {
        if self.owns_tables {
            // SAFETY: no CPU can use this tree. Each managed leaf owns one
            // frame reference. Borrowed mappings remain with their owner.
            unsafe { self.release_table(self.root_addr, 0, true) };
        }
    }
}

impl<F: FrameAllocator, P: PageFormat> PageMapper<F, P> {
    /// Recursively tear down an inactive tree, optionally keeping its root
    /// empty for reuse after a failed fork.
    unsafe fn release_table(&mut self, table: usize, level: u8, free_table: bool) {
        let entries = kernel_phys_to_virt(PhysicalAddress::new(table)).into_raw() as *mut usize;
        for index in 0..P::PAGE_SIZE / size_of::<usize>() {
            let slot = unsafe { entries.add(index) };
            let entry = unsafe { slot.read() };
            if entry == 0 {
                continue;
            }
            if !free_table {
                unsafe { slot.write(0) };
            }
            if level + 1 < P::LEVELS {
                if let Some(child) = P::table_address(entry) {
                    unsafe { self.release_table(child, level + 1, true) };
                }
            } else if entry & P::MANAGED != 0 {
                let frame = Self::recover_pfn(entry).expect("managed leaf");
                unsafe { self.allocator.free_frame(PhysicalAddress::new(frame)) }
                    .expect("invalid managed backing during cleanup");
            }
        }
        if free_table {
            unsafe { self.allocator.free_frame(PhysicalAddress::new(table)) }
                .expect("invalid page-table frame during cleanup");
        }
    }
}
