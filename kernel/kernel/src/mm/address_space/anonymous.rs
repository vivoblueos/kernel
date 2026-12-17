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

//! Private anonymous and file mappings, heap growth, and user fault dispatch.

use super::{
    vma::{MemoryBackend, Vma},
    AddressSpace, PageEntry, PageState, RegionState,
};
use crate::{
    arch::mmu::flush_tlb_all_inner_shareable,
    error,
    mm::{
        page_fault::{FaultAccess, PageFaultInfo, PageFaultKind, UserFaultError},
        paging::{mapper::FrameInit, FrameAllocator, PageFormat},
        CachePolicy, MemAttribute, MemFlags, MemType, VirtualAddress, MAX_USERSPACE_VADDR,
    },
};
use alloc::vec::Vec;

pub(crate) enum Placement {
    Hint(Option<usize>),
    Fixed { start: usize, replace: bool },
}

/// A fault checked against the current region read guard.
enum FaultMapping<'a> {
    CopyOnWrite(MemFlags),
    Private(&'a Vma),
}

#[derive(Debug, Eq, PartialEq)]
enum FaultAction {
    Resolved,
    ReadFile(super::file_mapping::FilePage),
}

impl AddressSpace {
    /// Reserve anonymous user pages at the requested address.
    pub fn reserve_anonymous(
        &self,
        start: usize,
        end: usize,
        flags: MemFlags,
    ) -> Result<Vma, error::Error> {
        let len = end.checked_sub(start).ok_or(error::code::EINVAL)?;
        self.map_private(
            Placement::Fixed {
                start,
                replace: false,
            },
            len,
            flags,
            MemoryBackend::Anonymous,
        )
    }

    pub(crate) fn map_private(
        &self,
        placement: Placement,
        len: usize,
        flags: MemFlags,
        backing: MemoryBackend,
    ) -> Result<Vma, error::Error> {
        validate_private_flags(flags)?;
        let page = PageEntry::PAGE_SIZE;
        if len == 0 || !len.is_multiple_of(page) {
            return Err(error::code::EINVAL);
        }
        #[cfg(enable_vfs)]
        if let MemoryBackend::File { offset, .. } = &backing
            && (!offset.is_multiple_of(page) || offset.checked_add(len).is_none())
        {
            return Err(error::code::EINVAL);
        }
        let mut state = self.regions.irqsave_write();
        let start = match placement {
            Placement::Fixed { start, replace } => {
                let end = start.checked_add(len).ok_or(error::code::EINVAL)?;
                self.validate_range(start, end)?;
                if !start.is_multiple_of(page) {
                    return Err(error::code::EINVAL);
                }
                if replace {
                    self.unmap_private_locked(&mut state, start, len)?;
                } else if Self::overlaps(&state.vmas, start, end) {
                    return Err(error::code::EEXIST);
                }
                start
            }
            Placement::Hint(hint) => hint
                .filter(|&start| {
                    start >= self.mmap_min
                        && start.is_multiple_of(page)
                        && start.checked_add(len).is_some_and(|end| {
                            end <= self.user_end() && !Self::overlaps(&state.vmas, start, end)
                        })
                })
                .or_else(|| state.find_free_range_high(self.mmap_min, self.user_end(), len, page))
                .ok_or(error::code::ENOMEM)?,
        };
        let mut vma = Vma::new(start, start + len, flags)?;
        vma.backend = backing;
        state.vmas.insert(start, vma.clone());
        Ok(vma)
    }

    /// Linux `brk`: return the resulting break, or the old break on failure.
    pub fn set_brk(&self, requested: usize) -> usize {
        let regions = &mut *self.regions.irqsave_write();
        let old = regions.heap_break;
        if requested == 0 || regions.heap_start == 0 || requested == old {
            return old;
        }
        let page = PageEntry::PAGE_SIZE;
        let Some(new_end) = requested.checked_add(page - 1).map(|v| v & !(page - 1)) else {
            return old;
        };
        let old_end = old.checked_add(page - 1).map(|v| v & !(page - 1));
        let Some(old_end) = old_end else {
            return old;
        };
        if requested < regions.heap_start || new_end > MAX_USERSPACE_VADDR.saturating_add(1) {
            return old;
        }
        if new_end > old_end {
            let overlaps_next = regions
                .vmas
                .range(regions.heap_start..new_end)
                .any(|(&start, vma)| start != regions.heap_start && vma.start() < new_end);
            if overlaps_next {
                return old;
            }
            if let Some(vma) = regions.vmas.get(&regions.heap_start) {
                if vma.backend != MemoryBackend::Anonymous || vma.end() != old_end {
                    return old;
                }
                if regions
                    .vmas
                    .get_mut(&regions.heap_start)
                    .unwrap()
                    .set_end(new_end)
                    .is_err()
                {
                    return old;
                }
            } else if new_end > regions.heap_start {
                let Ok(mut vma) = Vma::new(
                    regions.heap_start,
                    new_end,
                    MemFlags::USER | MemFlags::READ | MemFlags::WRITE,
                ) else {
                    return old;
                };
                vma.backend = MemoryBackend::Anonymous;
                regions.vmas.insert(regions.heap_start, vma);
            }
        } else if new_end < old_end {
            let mut pages = self.pages.irqsave_write();
            if !requested.is_multiple_of(page) {
                let base = requested & !(page - 1);
                if pages.mapper.translate(base).is_some() {
                    let flags = regions.vmas[&regions.heap_start].flags();
                    if pages.make_page_private(base, flags).is_err() {
                        return old;
                    }
                    // The direct map bypasses user write protection. Translate
                    // again after COW, which may have replaced the frame.
                    let physical = pages.mapper.translate(base).expect("resident heap page");
                    let tail = page - (requested - base);
                    let ptr = crate::mm::kernel_phys_to_virt(physical).into_raw() as *mut u8;
                    unsafe { ptr.add(requested - base).write_bytes(0, tail) };
                }
            }
            pages.release_private_pages(new_end, old_end);
            if new_end == regions.heap_start {
                regions.vmas.remove(&regions.heap_start);
            } else if let Some(vma) = regions.vmas.get_mut(&regions.heap_start) {
                vma.set_end(new_end)
                    .expect("the retained break interval is nonempty");
            }
        }
        regions.heap_break = requested;
        requested
    }

    /// Unmap a page-aligned interval occupied only by private mmap mappings.
    /// Holes are ignored. Loaded image and managed stack mappings are protected.
    pub fn unmap_private(&self, start: usize, len: usize) -> Result<(), error::Error> {
        let mut regions = self.regions.irqsave_write();
        self.unmap_private_locked(&mut regions, start, len)
    }

    fn unmap_private_locked(
        &self,
        regions: &mut RegionState,
        start: usize,
        len: usize,
    ) -> Result<(), error::Error> {
        let page = PageEntry::PAGE_SIZE;
        if len == 0 || !start.is_multiple_of(page) {
            return Err(error::code::EINVAL);
        }
        let rounded = len.checked_add(page - 1).ok_or(error::code::EINVAL)? & !(page - 1);
        let end = start.checked_add(rounded).ok_or(error::code::EINVAL)?;
        if start > MAX_USERSPACE_VADDR || end > MAX_USERSPACE_VADDR + 1 {
            return Err(error::code::EINVAL);
        }
        if regions.heap_start != 0 {
            let heap_end = regions
                .heap_break
                .checked_add(page - 1)
                .ok_or(error::code::EINVAL)?
                & !(page - 1);
            if start < heap_end && end > regions.heap_start {
                return Err(error::code::EINVAL);
            }
        }
        let overlap_count = regions
            .vmas
            .range(..end)
            .filter(|(_, vma)| vma.end() > start)
            .count();
        let mut overlaps = Vec::new();
        overlaps
            .try_reserve(overlap_count)
            .map_err(|_| error::code::ENOMEM)?;
        overlaps.extend(
            regions
                .vmas
                .range(..end)
                .filter(|(_, vma)| vma.end() > start)
                .map(|(&vstart, vma)| (vstart, vma.clone())),
        );
        if overlaps.iter().any(|(_, vma)| {
            regions
                .user_stack
                .is_some_and(|stack| stack.bottom() == vma.start())
                || matches!(
                    vma.backend,
                    MemoryBackend::Reserved | MemoryBackend::Image(_)
                )
        }) {
            return Err(error::code::EINVAL);
        }
        self.pages.irqsave_write().release_private_pages(start, end);
        for (vstart, vma) in overlaps {
            regions.vmas.remove(&vstart);
            if vma.start() < start {
                let mut left = vma.clone();
                left.set_end(start)?;
                regions.vmas.insert(left.start(), left);
            }
            if vma.end() > end {
                let mut right = vma;
                #[cfg(enable_vfs)]
                if let MemoryBackend::File { offset, .. } = &mut right.backend {
                    *offset += end - vstart;
                }
                right.set_start(end)?;
                regions.vmas.insert(end, right);
            }
        }
        Ok(())
    }

    pub(crate) fn resolve_page_fault(&self, fault: &PageFaultInfo) -> Result<(), UserFaultError> {
        loop {
            // File I/O may block. Retain only the file request and allocator
            // across it, then revalidate the mapping before installing the PTE.
            let (page, allocator) = {
                let regions = self.regions.irqsave_read();
                let (base, mapping) = regions.lookup_fault(fault)?;
                let mut pages = self.pages.irqsave_write();
                match pages.resolve_page_fault(base, mapping)? {
                    FaultAction::Resolved => return Ok(()),
                    FaultAction::ReadFile(page) => (page, *pages.mapper.allocator()),
                }
            };
            if page.populate(self, allocator)? {
                return Ok(());
            }
        }
    }
}

fn validate_private_flags(flags: MemFlags) -> Result<(), error::Error> {
    let allowed = MemFlags::USER | MemFlags::READ | MemFlags::WRITE | MemFlags::EXECUTE;
    if !flags.contains(MemFlags::USER)
        || flags.bits() & !allowed.bits() != 0
        || flags.contains(MemFlags::WRITE | MemFlags::EXECUTE)
    {
        return Err(error::code::EINVAL);
    }
    Ok(())
}

pub(super) fn attributes(flags: MemFlags) -> MemAttribute {
    MemAttribute {
        flags,
        memory_type: MemType::Normal(CachePolicy::WriteBack),
    }
}

impl<F: FrameAllocator> PageState<F> {
    /// Detach a shared page before writing through either its user mapping or
    /// the kernel's direct mapping. The caller holds the page-table lock.
    pub(super) fn make_page_private(
        &mut self,
        base: usize,
        flags: MemFlags,
    ) -> Result<bool, error::Error> {
        if !self.cow_pages.contains(&base) {
            return Ok(false);
        }
        unsafe {
            self.mapper.copy_on_write(
                VirtualAddress::new(base),
                attributes(flags),
                flush_tlb_all_inner_shareable,
            )
        }
        .map_err(|_| error::code::ENOMEM)?;
        self.cow_pages.retain(|&cow| cow != base);
        Ok(true)
    }

    pub(super) fn release_private_pages(&mut self, start: usize, end: usize) {
        let mut remaining = start..end;
        while let Some(run) = self.mapper.next_managed_range(remaining.clone()) {
            remaining.start = run.end;
            // SAFETY: the VMA and page locks exclude competing updates. The
            // walker yields only owned leaves and never spans a table boundary.
            unsafe {
                self.mapper.release_owned_range(
                    VirtualAddress::new(run.start),
                    run.len(),
                    flush_tlb_all_inner_shareable,
                )
            };
        }
        self.cow_pages.retain(|addr| !(start..end).contains(addr));
    }
}

impl RegionState {
    pub(super) fn initialize_brk(
        &mut self,
        image_end: usize,
        user_end: usize,
    ) -> Result<(), error::Error> {
        let page = PageEntry::PAGE_SIZE;
        let start = image_end.checked_add(page - 1).ok_or(error::code::EINVAL)? & !(page - 1);
        if start == 0 || start >= user_end {
            return Err(error::code::EINVAL);
        }
        if self.heap_start != 0 || AddressSpace::overlaps(&self.vmas, start, start + page) {
            return Err(error::code::EEXIST);
        }
        self.heap_start = start;
        self.heap_break = start;
        Ok(())
    }

    fn lookup_fault(
        &self,
        fault: &PageFaultInfo,
    ) -> Result<(usize, FaultMapping<'_>), UserFaultError> {
        let addr = fault
            .fault_address
            .ok_or(UserFaultError::Unsupported)?
            .into_raw();
        if addr > MAX_USERSPACE_VADDR || fault.kind == Some(PageFaultKind::AddressSize) {
            return Err(UserFaultError::Unmapped);
        }
        let vma = self.find_containing(addr).ok_or(UserFaultError::Unmapped)?;
        let access = match fault.access {
            FaultAccess::Read => MemFlags::READ,
            FaultAccess::Write => MemFlags::WRITE,
            FaultAccess::Execute => MemFlags::EXECUTE,
            FaultAccess::CacheMaintenanceOrAddressTranslation => {
                return Err(UserFaultError::Unsupported)
            }
        };
        if !vma.flags().contains(MemFlags::USER | access) {
            return Err(UserFaultError::AccessDenied);
        }
        let base = addr & !(PageEntry::PAGE_SIZE - 1);
        if fault.kind == Some(PageFaultKind::Permission) {
            if fault.access != FaultAccess::Write {
                return Err(UserFaultError::AccessDenied);
            }
            return Ok((base, FaultMapping::CopyOnWrite(vma.flags())));
        }
        if fault.kind != Some(PageFaultKind::Translation) {
            return Err(UserFaultError::Unsupported);
        }
        if vma.backend == MemoryBackend::Reserved {
            return Err(UserFaultError::Unsupported);
        }
        Ok((base, FaultMapping::Private(vma)))
    }
}

impl<F: FrameAllocator> PageState<F> {
    fn resolve_page_fault(
        &mut self,
        base: usize,
        mapping: FaultMapping<'_>,
    ) -> Result<FaultAction, UserFaultError> {
        let flags = match mapping {
            FaultMapping::CopyOnWrite(flags) => {
                if !self
                    .make_page_private(base, flags)
                    .map_err(|_| UserFaultError::OutOfMemory)?
                {
                    return Err(UserFaultError::AccessDenied);
                }
                return Ok(FaultAction::Resolved);
            }
            _ if self.mapper.translate(base).is_some() => return Ok(FaultAction::Resolved),
            FaultMapping::Private(vma) => {
                if let Some(page) = super::file_mapping::FilePage::at(vma, base) {
                    return Ok(FaultAction::ReadFile(page));
                }
                vma.flags()
            }
        };
        // The VMA owns the whole page. Initialization precedes publication of
        // the leaf, and synchronization covers walkers on every active CPU.
        unsafe {
            self.mapper.map_owned_range(
                VirtualAddress::new(base),
                PageEntry::PAGE_SIZE,
                attributes(flags),
                FrameInit::Zeroed,
                flush_tlb_all_inner_shareable,
            )
        }
        .map_err(|_| UserFaultError::OutOfMemory)?;
        Ok(FaultAction::Resolved)
    }

    /// Fork only the resident pages of a lazy stack or private mapping.
    pub(super) fn copy_resident_pages(
        &mut self,
        parent: &mut Self,
        vma: &Vma,
    ) -> Result<(), error::Error> {
        let mut remaining = vma.start()..vma.end();
        while let Some(run) = parent.mapper.next_managed_range(remaining.clone()) {
            remaining.start = run.end;
            let writable = vma.flags().contains(MemFlags::WRITE);
            if writable {
                let count = run.len() / PageEntry::PAGE_SIZE;
                self.cow_pages
                    .try_reserve(count)
                    .map_err(|_| error::code::ENOMEM)?;
                parent
                    .cow_pages
                    .try_reserve(count)
                    .map_err(|_| error::code::ENOMEM)?;
                self.cow_pages
                    .extend(run.clone().step_by(PageEntry::PAGE_SIZE));
                parent
                    .cow_pages
                    .extend(run.clone().step_by(PageEntry::PAGE_SIZE));
            }
            let flags = if writable {
                vma.flags() & !MemFlags::WRITE
            } else {
                vma.flags()
            };
            unsafe {
                parent.mapper.reprotect_range(
                    VirtualAddress::new(run.start),
                    run.len(),
                    attributes(flags),
                    flush_tlb_all_inner_shareable,
                )
            }
            .map_err(|_| error::code::ENOMEM)?;
            // The parent is locked and the child's table is still inactive.
            unsafe {
                self.mapper.duplicate_shared_range(
                    &parent.mapper,
                    VirtualAddress::new(run.start),
                    run.len(),
                    attributes(flags),
                    || {},
                )
            }
            .map_err(|_| error::code::ENOMEM)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use crate::mm::address_space::vma::MemoryBackend;

    use super::*;
    use blueos_test_macro::test;

    fn translation(addr: usize, access: FaultAccess) -> PageFaultInfo {
        PageFaultInfo {
            fault_address: Some(VirtualAddress::new(addr)),
            kind: Some(PageFaultKind::Translation),
            access,
            level: None,
        }
    }

    #[test]
    fn anonymous_faults_respect_reservations_and_fork_sparse_pages() {
        let p = PageEntry::PAGE_SIZE;
        let parent = AddressSpace::new().unwrap();
        let read = MemFlags::READ | MemFlags::USER;
        let rw = read | MemFlags::WRITE;
        let end = parent.user_end();
        let start = end - 2 * p;
        assert!(parent.reserve_anonymous(start + 1, end, rw).is_err());
        assert!(parent
            .reserve_anonymous(start, end, rw | MemFlags::GLOBAL)
            .is_err());
        parent.reserve_anonymous(start, end, rw).unwrap();
        parent.reserve_anonymous(p, 2 * p, read).unwrap();
        parent.reserve(2 * p, 3 * p, rw).unwrap();
        for (addr, access, reason) in [
            (end, FaultAccess::Read, UserFaultError::Unmapped),
            (p, FaultAccess::Write, UserFaultError::AccessDenied),
            (start, FaultAccess::Execute, UserFaultError::AccessDenied),
            (2 * p, FaultAccess::Read, UserFaultError::Unsupported),
        ] {
            assert_eq!(
                parent.resolve_page_fault(&translation(addr, access)),
                Err(reason)
            );
        }

        let last = translation(end - 1, FaultAccess::Write);
        parent.resolve_page_fault(&last).unwrap();
        parent.write_image(end - 1, &[0xa5]).unwrap();
        parent.resolve_page_fault(&last).unwrap();
        assert!(parent
            .pages
            .irqsave_read()
            .mapper
            .translate(start)
            .is_none());

        // Empty reservations must survive fork without allocating backing.
        let child = AddressSpace::new().unwrap();
        child.duplicate_from(&parent).unwrap();
        assert!(child.find_containing(2 * p).is_some());
        assert!(child.pages.irqsave_read().mapper.translate(2 * p).is_none());
        let mut byte = [0];
        child.read_image(end - 1, &mut byte).unwrap();
        assert_eq!(byte, [0xa5]);
        child.write_image(end - 1, &[1]).unwrap();
        parent.read_image(end - 1, &mut byte).unwrap();
        assert_eq!(byte, [0xa5]);
        assert!(child.pages.irqsave_read().mapper.translate(start).is_none());
        child
            .resolve_page_fault(&translation(start, FaultAccess::Read))
            .unwrap();
        child.read_image(start, &mut byte).unwrap();
        assert_eq!(byte, [0]);
    }

    #[test]
    fn sparse_stack_fork_preserves_holes_and_rejects_munmap() {
        let p = PageEntry::PAGE_SIZE;
        let parent = AddressSpace::new().unwrap();
        let layout = parent.init_user_stack(3 * p).unwrap();
        let base = layout.bottom();
        parent.write_user_stack(base, &[1]).unwrap();
        parent.write_user_stack(base + 2 * p, &[2]).unwrap();
        let child = AddressSpace::new().unwrap();
        child.duplicate_from(&parent).unwrap();
        assert_eq!(child.user_stack(), Some(layout));
        assert!(child
            .pages
            .irqsave_read()
            .mapper
            .translate(base + p)
            .is_none());
        assert_eq!(child.unmap_private(base, p), Err(error::code::EINVAL));
        assert_eq!(
            child.unmap_private(layout.guard_start(), p),
            Err(error::code::EINVAL)
        );
        child.write_user_stack(base, &[3]).unwrap();
        let mut byte = [0];
        parent.read_image(base, &mut byte).unwrap();
        assert_eq!(byte, [1]);
        child.read_image(base + 2 * p, &mut byte).unwrap();
        assert_eq!(byte, [2]);
    }

    #[test]
    fn shrinking_brk_does_not_clear_a_forked_childs_heap() {
        let p = PageEntry::PAGE_SIZE;
        let parent = AddressSpace::new().unwrap();
        parent
            .regions
            .irqsave_write()
            .initialize_brk(p, parent.user_end())
            .unwrap();
        assert_eq!(parent.set_brk(3 * p), 3 * p);
        let tail = 2 * p - 1;
        parent
            .resolve_page_fault(&translation(tail, FaultAccess::Write))
            .unwrap();
        parent.write_image(tail, &[0xa5]).unwrap();
        let child = AddressSpace::new().unwrap();
        child.duplicate_from(&parent).unwrap();
        assert_eq!(parent.set_brk(p + 1), p + 1);
        let mut byte = [0];
        child.read_image(tail, &mut byte).unwrap();
        assert_eq!(byte, [0xa5]);
        assert_eq!(parent.set_brk(2 * p), 2 * p);
        parent.read_image(tail, &mut byte).unwrap();
        assert_eq!(byte, [0]);
    }

    #[test]
    fn concurrent_anonymous_faults_share_one_frame() {
        use crate::sync::ConstBarrier;
        use alloc::sync::Arc;
        let space = Arc::new(AddressSpace::new().unwrap());
        let base = PageEntry::PAGE_SIZE;
        space
            .reserve_anonymous(base, 2 * base, MemFlags::USER | MemFlags::READ)
            .unwrap();
        let start = Arc::new(ConstBarrier::<3>::new());
        let done = Arc::new(ConstBarrier::<3>::new());
        for _ in 0..2 {
            let (space, start, done) = (space.clone(), start.clone(), done.clone());
            crate::thread::spawn(move || {
                start.wait();
                space
                    .resolve_page_fault(&translation(base, FaultAccess::Read))
                    .unwrap();
                done.wait();
            })
            .unwrap();
        }
        start.wait();
        done.wait();
        let state = space.pages.irqsave_read();
        assert!(state.mapper.translate(base).is_some());
    }

    #[test]
    fn anonymous_fault_oom_returns_allocated_tables() {
        use crate::mm::paging::first_fit::{tests::Fixture, FrameState};
        let fixture = Fixture::new([FrameState::Free; 2]);
        let allocator = fixture.frame_allocator();
        let mut regions = RegionState::default();
        let mut state = PageState::new(allocator).unwrap();
        let p = PageEntry::PAGE_SIZE;
        let mut vma = Vma::new(p, 2 * p, MemFlags::USER | MemFlags::READ).unwrap();
        vma.backend = MemoryBackend::Anonymous;
        regions.vmas.insert(p, vma);
        let free = allocator.frame_stats().unwrap().free;
        let (base, mapping) = regions
            .lookup_fault(&translation(p, FaultAccess::Read))
            .unwrap();
        assert_eq!(
            state.resolve_page_fault(base, mapping),
            Err(UserFaultError::OutOfMemory)
        );
        assert!(state.mapper.translate(p).is_none());
        assert_eq!(allocator.frame_stats().unwrap().free, free);
    }
}
