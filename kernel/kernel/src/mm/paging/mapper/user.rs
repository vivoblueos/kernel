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

//! User mappings own one allocator reference per managed leaf, including
//! temporarily inaccessible leaves. The address-space page lock serializes
//! walks, publication, COW and teardown. Only fork creates shared references.

use super::PageMapper;
use crate::{
    arch::{
        mmu::{flush_tlb_all_inner_shareable, publish_frame_contents},
        page::PageEntry,
    },
    error,
    mm::{
        kernel_phys_to_virt,
        paging::{
            first_fit::{FirstFitFrameAllocator, OwnedFrame},
            FrameAllocator, PageFormat,
        },
        MemAttribute, MemFlags, PhysicalAddress, VirtualAddress, MAX_USERSPACE_VADDR,
    },
};
use core::ops::Range;

#[must_use = "dropping a user table releases its managed frames and page tables"]
pub(crate) struct UserPageTable<'a> {
    mapper: PageMapper<&'a FirstFitFrameAllocator>,
}

impl<'a> UserPageTable<'a> {
    pub(crate) fn new(allocator: &'a FirstFitFrameAllocator) -> Result<Self, error::Error> {
        // SAFETY: this allocator supplies disjoint, direct-map-writable frames.
        // The configured user root starts inactive and is retired before drop.
        let mapper = unsafe { PageMapper::create(allocator) }.map_err(|_| error::code::ENOMEM)?;
        Ok(Self { mapper })
    }

    pub(crate) fn allocator(&self) -> &'a FirstFitFrameAllocator {
        self.mapper.allocator
    }

    pub(crate) fn root_address(&self) -> PhysicalAddress {
        self.mapper.root_address()
    }

    pub(crate) fn translate(&self, va: usize) -> Option<PhysicalAddress> {
        self.mapper.translate(va)
    }

    #[cfg(test)]
    pub(crate) fn test_mapper(&mut self) -> &mut PageMapper<&'a FirstFitFrameAllocator> {
        &mut self.mapper
    }

    pub(crate) fn map_zeroed(&mut self, va: usize, attr: MemAttribute) -> Result<(), error::Error> {
        let frame = self
            .allocator()
            .alloc_zeroed_frame()
            .ok_or(error::code::ENOMEM)?;
        self.map_owned(va, frame, attr)
    }

    /// Transfer the reference only after installing the initialized leaf.
    pub(crate) fn map_owned(
        &mut self,
        va: usize,
        frame: OwnedFrame<'_>,
        attr: MemAttribute,
    ) -> Result<(), error::Error> {
        if va > MAX_USERSPACE_VADDR
            || !va.is_multiple_of(PageEntry::PAGE_SIZE)
            || !attr.flags.contains(MemFlags::USER)
            || self.mapper.occupied(va)
        {
            return Err(error::code::EINVAL);
        }
        let addr = VirtualAddress::new(va);
        if self.mapper.map_owned_frame(addr, frame, attr).is_err() {
            // SAFETY: a single-page insertion cannot fail after publishing a
            // leaf. Only partially allocated intermediate tables need pruning.
            unsafe {
                self.mapper.release_owned_range(
                    addr,
                    PageEntry::PAGE_SIZE,
                    flush_tlb_all_inner_shareable,
                )
            };
            return Err(error::code::ENOMEM);
        }
        flush_tlb_all_inner_shareable();
        Ok(())
    }

    /// Resolve both faulting user writes and kernel writes via the direct map.
    /// The caller keeps the VMA and page locks until the write is complete.
    pub(crate) fn ensure_writable(
        &mut self,
        va: usize,
        attr: MemAttribute,
    ) -> Result<PhysicalAddress, error::Error> {
        if va > MAX_USERSPACE_VADDR
            || !va.is_multiple_of(PageEntry::PAGE_SIZE)
            || !attr.flags.contains(MemFlags::USER | MemFlags::WRITE)
            || attr.flags.contains(MemFlags::EXECUTE)
        {
            return Err(error::code::EACCES);
        }
        let (slot, entry) = self.mapper.valid_leaf(va).ok_or(error::code::EACCES)?;
        let old = PageEntry::table_address(entry).ok_or(error::code::EACCES)?;
        let frame = PhysicalAddress::new(old);
        if entry & PageEntry::MANAGED == 0 {
            return Err(error::code::EACCES);
        }
        if entry & PageEntry::COW == 0 {
            // Another writer may already have resolved the same fault.
            return PageEntry::user_writable(entry)
                .then_some(frame)
                .ok_or(error::code::EACCES);
        }
        let copy = self
            .allocator()
            .alloc_owned_frame()
            .ok_or(error::code::ENOMEM)?;
        let new = copy.address();
        let src = kernel_phys_to_virt(frame).into_raw() as *const u8;
        let dst = kernel_phys_to_virt(new).into_raw() as *mut u8;
        // SAFETY: the old page stays shared read-only and the new frame is
        // exclusively owned. Break before make when changing the output PA.
        let desc = PageEntry::get_translate(new.into_raw(), attr, false) | PageEntry::MANAGED;
        unsafe {
            core::ptr::copy_nonoverlapping(src, dst, PageEntry::PAGE_SIZE);
            slot.write_volatile(0);
        }
        flush_tlb_all_inner_shareable();
        unsafe { slot.write_volatile(desc) };
        let _ = copy.into_raw();
        publish_frame_contents();
        // SAFETY: the stale translation is gone and the new leaf owns its copy.
        unsafe { self.allocator().free_frame(frame) }.expect("release COW reference");
        Ok(new)
    }

    pub(crate) fn unmap_range(&mut self, mut range: Range<usize>) {
        while let Some(run) = self.mapper.next_managed_range(range.clone()) {
            range.start = run.end;
            // SAFETY: runs contain only managed leaves. The caller holds the
            // VMA and page locks and revokes access before releasing frames.
            unsafe {
                self.mapper.release_owned_range(
                    VirtualAddress::new(run.start),
                    run.len(),
                    flush_tlb_all_inner_shareable,
                )
            };
        }
    }

    /// Inherit managed pages, preserving both genuine read-only pages and
    /// existing COW mappings. The caller holds both page locks and keeps the
    /// child inactive until fork succeeds.
    pub(crate) fn fork_range(
        &mut self,
        parent: &mut Self,
        mut range: Range<usize>,
    ) -> Result<(), error::Error> {
        #[cfg(test)]
        if !core::ptr::eq(self.allocator(), parent.allocator()) {
            return Err(error::code::EINVAL);
        }
        while let Some(run) = parent.mapper.next_managed_range(range.clone()) {
            range.start = run.end;
            for va in run.step_by(PageEntry::PAGE_SIZE) {
                let src = parent
                    .mapper
                    .existing_slot(va)
                    .expect("managed parent leaf");
                let entry = unsafe { src.read() };
                let phys = PageMapper::<&FirstFitFrameAllocator>::recover_pfn(entry)
                    .expect("managed backing");
                let dst = self.mapper.leaf_slot(va).map_err(|_| error::code::ENOMEM)?;
                if unsafe { dst.read() } != 0 {
                    return Err(error::code::EEXIST);
                }
                let child = Self::fork_descriptor(entry);
                self.mapper
                    .allocator
                    .retain_frame(PhysicalAddress::new(phys))
                    .map_err(|_| error::code::ENOMEM)?;
                // SAFETY: unpublished empty child. No fallible operation may
                // intervene between acquiring a reference and installing it.
                unsafe { dst.write(child) };
                if entry != child {
                    unsafe { src.write_volatile(child) };
                    flush_tlb_all_inner_shareable();
                }
            }
        }
        Ok(())
    }

    fn fork_descriptor(entry: usize) -> usize {
        if PageEntry::user_writable(entry) {
            PageEntry::write_protect(entry) | PageEntry::COW
        } else {
            entry
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mm::{
        paging::first_fit::{tests::Fixture, FrameState},
        CachePolicy, MemType,
    };
    use blueos_test_macro::test;

    const P: usize = PageEntry::PAGE_SIZE;

    fn attributes(flags: MemFlags) -> MemAttribute {
        MemAttribute {
            flags: flags | MemFlags::USER | MemFlags::READ,
            memory_type: MemType::Normal(CachePolicy::WriteBack),
        }
    }

    #[test]
    fn readonly_and_cow_leaves_have_distinct_write_semantics() {
        let fixture = Fixture::new([FrameState::Free; 16]);
        let allocator = fixture.frame_allocator();
        let mut parent = UserPageTable::new(allocator).unwrap();
        let mut child = UserPageTable::new(allocator).unwrap();
        let rw = attributes(MemFlags::WRITE);
        parent.map_zeroed(P, attributes(MemFlags::empty())).unwrap();
        parent.map_zeroed(2 * P, rw).unwrap();
        child.fork_range(&mut parent, P..3 * P).unwrap();
        for table in [&mut parent, &mut child] {
            let ro = table.mapper.leaf_descriptor(P).unwrap();
            let cow = table.mapper.leaf_descriptor(2 * P).unwrap();
            assert_eq!(ro & PageEntry::COW, 0);
            assert_ne!(cow & PageEntry::COW, 0);
            assert!(!PageEntry::user_writable(cow));
            assert_eq!(table.ensure_writable(P, rw), Err(error::code::EACCES));
        }
        // Reject both an out-of-range alias of the COW page and an empty leaf.
        let before = allocator.frame_stats().unwrap();
        let alias = (2 * P) | (1usize << PageEntry::VIRT_ADDR_BITS);
        for target in [alias, 3 * P] {
            assert_eq!(child.ensure_writable(target, rw), Err(error::code::EACCES));
            assert_eq!(allocator.frame_stats().unwrap(), before);
        }
        let addr = VirtualAddress::new(2 * P);
        let none = MemAttribute {
            flags: MemFlags::empty(),
            ..rw
        };
        // SAFETY: neither test root has ever been activated.
        unsafe {
            child.mapper.reprotect_range(addr, P, none, || {}).unwrap();
            child.mapper.reprotect_range(addr, P, rw, || {}).unwrap();
        }
        let restored = child.mapper.leaf_descriptor(2 * P).unwrap();
        assert!(!PageEntry::user_writable(restored));
        assert_ne!(restored & PageEntry::COW, 0);
        let held = allocator
            .alloc_owned_frames(allocator.frame_stats().unwrap().free)
            .unwrap();
        assert_eq!(child.ensure_writable(2 * P, rw), Err(error::code::ENOMEM));
        assert_eq!(child.mapper.leaf_descriptor(2 * P), Some(restored));
        drop(held);
        child.ensure_writable(2 * P, rw).unwrap();
        let private = child.mapper.leaf_descriptor(2 * P).unwrap();
        assert_eq!(private & PageEntry::COW, 0);
        assert!(PageEntry::user_writable(private));
        assert_ne!(child.translate(2 * P), parent.translate(2 * P));
        drop(child);
        drop(parent);
        assert_eq!(allocator.frame_stats().unwrap().free, 16);
    }
}
