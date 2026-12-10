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

//! Demand-zero user data pages.

use super::{AddressSpace, AddressSpaceState, PageEntry, Vma};
use crate::{
    arch::mmu::flush_tlb_all_inner_shareable,
    error,
    mm::{
        page_fault::{FaultAccess, PageFaultInfo, PageFaultKind, UserFaultError},
        paging::{mapper::FrameInit, FrameAllocator, PageFormat},
        CachePolicy, MemAttribute, MemFlags, MemType, VirtualAddress, MAX_USERSPACE_VADDR,
    },
};

impl AddressSpace {
    /// Reserve page-aligned private user data. Backing is allocated on first access
    /// and remains owned by the address space until destruction.
    pub fn reserve_anonymous(
        &self,
        start: usize,
        end: usize,
        flags: MemFlags,
    ) -> Result<Vma, error::Error> {
        let read = MemFlags::USER | MemFlags::READ;
        if !start.is_multiple_of(PageEntry::PAGE_SIZE)
            || !end.is_multiple_of(PageEntry::PAGE_SIZE)
            || !(flags == read || flags == (read | MemFlags::WRITE))
        {
            return Err(error::code::EINVAL);
        }
        let mut vma = Vma::new(start, end, flags)?;
        vma.anonymous = true;
        self.insert(vma)?;
        Ok(vma)
    }

    pub(crate) fn resolve_page_fault(&self, fault: &PageFaultInfo) -> Result<(), UserFaultError> {
        self.state.irqsave_lock().resolve_page_fault(fault)
    }
}

fn attributes(flags: MemFlags) -> MemAttribute {
    MemAttribute {
        flags,
        memory_type: MemType::Normal(CachePolicy::WriteBack),
    }
}

impl<F: FrameAllocator> AddressSpaceState<F> {
    /// Detach a shared page before writing through either its user mapping or
    /// the kernel's direct mapping. The caller holds the address-space lock.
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

    fn resolve_page_fault(&mut self, fault: &PageFaultInfo) -> Result<(), UserFaultError> {
        let addr = fault
            .fault_address
            .ok_or(UserFaultError::Unsupported)?
            .into_raw();
        if addr > MAX_USERSPACE_VADDR || fault.kind == Some(PageFaultKind::AddressSize) {
            return Err(UserFaultError::Unmapped);
        }
        let vma = self
            .vmas
            .range(..=addr)
            .next_back()
            .map(|(_, vma)| *vma)
            .filter(|vma| vma.contains(addr))
            .ok_or(UserFaultError::Unmapped)?;
        let access = match fault.access {
            FaultAccess::Read => MemFlags::READ,
            FaultAccess::Write => MemFlags::WRITE,
            FaultAccess::Execute => MemFlags::EXECUTE,
            FaultAccess::CacheMaintenanceOrAddressTranslation => {
                return Err(UserFaultError::Unsupported)
            }
        };
        if fault.kind == Some(PageFaultKind::Permission) {
            let base = addr & !(PageEntry::PAGE_SIZE - 1);
            if fault.access == FaultAccess::Write
                && self
                    .make_page_private(base, vma.flags())
                    .map_err(|_| UserFaultError::OutOfMemory)?
            {
                return Ok(());
            }
            return Err(UserFaultError::AccessDenied);
        }
        if !vma.flags().contains(MemFlags::USER | access) {
            return Err(UserFaultError::AccessDenied);
        }
        if fault.kind != Some(PageFaultKind::Translation) {
            return Err(UserFaultError::Unsupported);
        }
        let page = PageEntry::PAGE_SIZE;
        let base = addr & !(page - 1);
        let is_stack = self
            .user_stack
            .is_some_and(|layout| layout.bottom() <= addr && addr < layout.top());
        if is_stack {
            if self.mapper.translate(base).is_some() {
                return Ok(());
            }
            self.stack_pages
                .try_reserve(1)
                .map_err(|_| UserFaultError::OutOfMemory)?;
            unsafe {
                self.mapper.map_owned_range(
                    VirtualAddress::new(base),
                    page,
                    attributes(vma.flags()),
                    FrameInit::Zeroed,
                    flush_tlb_all_inner_shareable,
                )
            }
            .map_err(|_| UserFaultError::OutOfMemory)?;
            self.stack_pages.push(base);
            return Ok(());
        }
        if !vma.anonymous {
            return Err(UserFaultError::Unsupported);
        }
        // Another CPU may have published this page while we waited for the lock.
        // Anonymous data pages retain the VMA's permissions for their lifetime.
        if self.mapper.translate(base).is_some() {
            return Ok(());
        }
        self.anonymous_pages
            .try_reserve(1)
            .map_err(|_| UserFaultError::OutOfMemory)?;
        // The VMA owns the whole page. Initialization precedes publication of
        // the leaf, and synchronization covers walkers on every active CPU.
        unsafe {
            self.mapper.map_owned_range(
                VirtualAddress::new(base),
                page,
                attributes(vma.flags()),
                FrameInit::Zeroed,
                flush_tlb_all_inner_shareable,
            )
        }
        .map_err(|_| UserFaultError::OutOfMemory)?;
        self.anonymous_pages.push(base);
        Ok(())
    }

    pub(super) fn copy_anonymous_pages(
        &mut self,
        parent: &mut Self,
        vma: Vma,
    ) -> Result<(), error::Error> {
        for &addr in parent
            .anonymous_pages
            .iter()
            .filter(|&&addr| vma.contains(addr))
        {
            self.anonymous_pages
                .try_reserve(1)
                .map_err(|_| error::code::ENOMEM)?;
            let writable = vma.flags().contains(MemFlags::WRITE);
            if writable {
                self.cow_pages
                    .try_reserve(1)
                    .map_err(|_| error::code::ENOMEM)?;
                parent
                    .cow_pages
                    .try_reserve(1)
                    .map_err(|_| error::code::ENOMEM)?;
                self.cow_pages.push(addr);
                parent.cow_pages.push(addr);
            }
            let flags = if writable {
                vma.flags() & !MemFlags::WRITE
            } else {
                vma.flags()
            };
            unsafe {
                parent.mapper.reprotect_range(
                    VirtualAddress::new(addr),
                    PageEntry::PAGE_SIZE,
                    attributes(flags),
                    flush_tlb_all_inner_shareable,
                )
            }
            .map_err(|_| error::code::ENOMEM)?;
            // The parent is locked and the child's table is still inactive.
            unsafe {
                self.mapper.duplicate_shared_range(
                    &parent.mapper,
                    VirtualAddress::new(addr),
                    PageEntry::PAGE_SIZE,
                    attributes(flags),
                    || {},
                )
            }
            .map_err(|_| error::code::ENOMEM)?;
            self.anonymous_pages.push(addr);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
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
        assert!(parent
            .protect_image(start, 2 * p, MemFlags::empty())
            .is_err());
        parent.release_image(start, 2 * p);
        parent.write_image(end - 1, &[0xa5]).unwrap();
        parent.resolve_page_fault(&last).unwrap();
        assert_eq!(parent.state.irqsave_lock().anonymous_pages.len(), 1);

        // The ordinary reservation carries no backing and is not part of this fork.
        parent.remove(2 * p).unwrap();
        let child = AddressSpace::new().unwrap();
        child.duplicate_from(&parent).unwrap();
        let mut byte = [0];
        child.read_image(end - 1, &mut byte).unwrap();
        assert_eq!(byte, [0xa5]);
        child.write_image(end - 1, &[1]).unwrap();
        parent.read_image(end - 1, &mut byte).unwrap();
        assert_eq!(byte, [0xa5]);
        assert_eq!(child.state.irqsave_lock().anonymous_pages.len(), 1);
        child
            .resolve_page_fault(&translation(start, FaultAccess::Read))
            .unwrap();
        child.read_image(start, &mut byte).unwrap();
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
        let state = space.state.irqsave_lock();
        assert_eq!(state.anonymous_pages.as_slice(), &[base]);
        assert!(state.mapper.translate(base).is_some());
    }

    #[test]
    fn anonymous_fault_oom_returns_allocated_tables() {
        use crate::mm::paging::first_fit::{tests::Fixture, FrameState};
        let fixture = Fixture::new([FrameState::Free; 2]);
        let allocator = fixture.frame_allocator();
        let mut state = AddressSpaceState::new(allocator).unwrap();
        let p = PageEntry::PAGE_SIZE;
        let mut vma = Vma::new(p, 2 * p, MemFlags::USER | MemFlags::READ).unwrap();
        vma.anonymous = true;
        state.vmas.insert(p, vma);
        let free = allocator.frame_stats().unwrap().free;
        assert_eq!(
            state.resolve_page_fault(&translation(p, FaultAccess::Read)),
            Err(UserFaultError::OutOfMemory)
        );
        assert!(state.anonymous_pages.is_empty());
        assert!(state.mapper.translate(p).is_none());
        assert_eq!(allocator.frame_stats().unwrap().free, free);
    }
}
