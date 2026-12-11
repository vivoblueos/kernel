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

//! Read private file pages through the direct map before publishing a user PTE.

use super::{
    anonymous::attributes,
    vma::{MemoryBackend, Vma},
    AddressSpace, PageEntry,
};
use crate::{
    arch::mmu::flush_tlb_all_inner_shareable,
    mm::{
        kernel_phys_to_virt,
        page_fault::UserFaultError,
        paging::{
            first_fit::{FirstFitFrameAllocator, FrameAllocation},
            PageFormat,
        },
        MemFlags, VirtualAddress,
    },
};
use blueos_loader::{
    memory::{TargetAddress, TargetRange},
    CodeCache,
};

fn read_frame<'a>(
    allocator: &'a FirstFitFrameAllocator,
    page: &FilePage,
) -> Result<FrameAllocation<'a>, UserFaultError> {
    let frame = allocator
        .alloc_zeroed_frame()
        .ok_or(UserFaultError::OutOfMemory)?;
    let addr = kernel_phys_to_virt(frame.address()).into_raw();
    // The guard exclusively owns this initialized page throughout the read.
    let bytes = unsafe { core::slice::from_raw_parts_mut(addr as *mut u8, PageEntry::PAGE_SIZE) };
    match &page.backing {
        #[cfg(enable_vfs)]
        MemoryBackend::File { source, offset } => {
            if source
                .read_page(*offset, bytes)
                .map_err(|_| UserFaultError::FileIo)?
                == 0
            {
                return Err(UserFaultError::BeyondEof);
            }
        }
        MemoryBackend::Image(image) => image
            .read(page.base, bytes)
            .map_err(|_| UserFaultError::FileIo)?,
        _ => return Err(UserFaultError::Unsupported),
    }
    if page.flags.contains(MemFlags::EXECUTE) {
        crate::arch::Aarch64CodeCache::new()
            .synchronize(TargetRange::new(
                TargetAddress::new(addr as u64),
                PageEntry::PAGE_SIZE as u64,
            ))
            .map_err(|_| UserFaultError::FileIo)?;
    }
    Ok(frame)
}

/// Identifies the file bytes requested before dropping the address-space lock.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct FilePage {
    base: usize,
    backing: MemoryBackend,
    flags: MemFlags,
}

impl FilePage {
    pub(super) fn at(vma: &Vma, base: usize) -> Option<Self> {
        let backing = match &vma.backend {
            #[cfg(enable_vfs)]
            MemoryBackend::File { source, offset } => MemoryBackend::File {
                source: source.clone(),
                offset: offset + (base - vma.start()),
            },
            MemoryBackend::Image(image) => MemoryBackend::Image(image.clone()),
            _ => return None,
        };
        Some(Self {
            base,
            backing,
            flags: vma.flags(),
        })
    }

    /// Return false if the fault must be retried against a replacement VMA.
    pub(super) fn populate(
        &self,
        space: &AddressSpace,
        allocator: &FirstFitFrameAllocator,
    ) -> Result<bool, UserFaultError> {
        let frame = read_frame(allocator, self);
        let mut state = space.state.irqsave_lock();
        let current = state
            .vmas
            .range(..=self.base)
            .next_back()
            .filter(|(_, vma)| vma.contains(self.base))
            .and_then(|(_, vma)| Self::at(vma, self.base));
        if current.as_ref() != Some(self) {
            return Ok(false);
        }
        if state.mapper.translate(self.base).is_some() {
            return Ok(true);
        }
        let frame = frame?;
        state
            .private_pages
            .try_reserve(1)
            .map_err(|_| UserFaultError::OutOfMemory)?;
        let va = VirtualAddress::new(self.base);
        if state
            .mapper
            .map_range(
                va,
                frame.address(),
                PageEntry::PAGE_SIZE,
                attributes(self.flags),
            )
            .is_err()
        {
            // No leaf was installed. Reclaim intermediate tables created by the walk.
            unsafe {
                state.mapper.release_owned_range(
                    va,
                    PageEntry::PAGE_SIZE,
                    flush_tlb_all_inner_shareable,
                )
            };
            return Err(UserFaultError::OutOfMemory);
        }
        let _physical = frame.into_raw();
        state.private_pages.push(self.base);
        flush_tlb_all_inner_shareable();
        Ok(true)
    }
}
