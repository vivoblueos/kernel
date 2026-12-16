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

//! Demand-paged image allocator backed by a user [`AddressSpace`].
//!
//! Implements the loader crate's [`ImageAllocator`] and [`ImageMapping`] traits
//! without installing user PTEs. Each allocation keeps its reader and every
//! loader write in an [`ImageBacking`], which the VMAs retain so a fault can
//! reconstruct a single page. Dropping the allocation retires its VMAs. All
//! work happens on the inactive table before the address space is published
//! to a user thread.

#![cfg(paging)]

use alloc::{sync::Arc, vec::Vec};
use core::{cell::Cell, fmt, ops::Range};

use blueos_loader::{
    error::{ErrorContext, LoadErrorKind},
    memory::{
        AllocationOffset, ImageLayout, Placement, ProtectionLevel, TargetAddress, TargetRange,
    },
    CodeCache, ElfReader, ImageAllocator, ImageMapping, LoadError, LoadResult, MemoryPermissions,
};

use crate::mm::{address_space::AddressSpace, paging::PageFormat, MemFlags};

const PAGE: usize = crate::arch::page::PageEntry::PAGE_SIZE;

fn error(kind: LoadErrorKind) -> LoadError {
    LoadError::new(kind, ErrorContext::None)
}

/// A shared reader that demand faults can use after the load returns.
pub type Source = Arc<dyn ElfReader + Send + Sync>;

enum Contents {
    File(u64),
    Bytes(Vec<u8>),
    Zero,
}

struct Extent {
    range: Range<usize>,
    contents: Contents,
}

/// Shared by this image's VMAs and descendants created by fork.
pub(crate) struct ImageBacking {
    base: usize,
    source: Source,
    extents: Vec<Extent>,
}

impl fmt::Debug for ImageBacking {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ImageBacking")
            .field("base", &self.base)
            .finish_non_exhaustive()
    }
}

impl PartialEq for ImageBacking {
    fn eq(&self, other: &Self) -> bool {
        core::ptr::eq(self, other)
    }
}
impl Eq for ImageBacking {}

impl ImageBacking {
    pub(crate) fn read(&self, addr: usize, dst: &mut [u8]) -> LoadResult<()> {
        let offset = addr
            .checked_sub(self.base)
            .ok_or_else(|| error(LoadErrorKind::OutOfBounds))?;
        let end = offset
            .checked_add(dst.len())
            .ok_or_else(|| error(LoadErrorKind::IntegerOverflow))?;
        dst.fill(0);
        // Later writes overlay the original segment bytes (relative relocations).
        for extent in &self.extents {
            let lo = offset.max(extent.range.start);
            let hi = end.min(extent.range.end);
            if lo >= hi {
                continue;
            }
            let from = lo - extent.range.start;
            let to = &mut dst[lo - offset..hi - offset];
            match &extent.contents {
                Contents::File(pos) => self.source.read_exact_at(pos + from as u64, to)?,
                Contents::Bytes(bytes) => to.copy_from_slice(&bytes[from..from + to.len()]),
                Contents::Zero => to.fill(0),
            }
        }
        Ok(())
    }
}

#[derive(Clone)]
pub(super) struct ImageRegion {
    pub(super) range: Range<usize>,
    pub(super) flags: MemFlags,
}

/// Image allocator that loads segments into a user [`AddressSpace`].
///
/// Holds a shared reference to the address space and the readers of the images
/// being loaded. Each allocation owns its VMAs and backing until it is
/// dropped. The space must outlive every allocation prepared from it. Prepare
/// succeeds only while the table is still inactive.
#[must_use = "dropping the allocator does not release its allocations"]
pub struct AddressSpaceImageAllocator {
    aspace: Arc<AddressSpace>,
    sources: Vec<Source>,
}

impl AddressSpaceImageAllocator {
    /// Wrap a user address space for loading `sources`, in allocation order.
    pub fn new(aspace: Arc<AddressSpace>, sources: Vec<Source>) -> Self {
        Self { aspace, sources }
    }
}

/// One image allocation inside a user [`AddressSpace`].
///
/// The allocation does not own the address space; the caller must keep it
/// alive while the mapping is in use. Offsets are relative to `base`; the
/// whole span `[base, base+len)` is covered by VMAs that fault into the shared
/// backing.
#[must_use = "keep the mapping alive while its image is in use"]
pub struct AddressSpaceImageMapping {
    aspace: Arc<AddressSpace>,
    backing: Arc<ImageBacking>,
    regions: Vec<ImageRegion>,
    size: usize,
    align: u64,
    // Set once the address space owns the installed VMAs; see `retain_installed`.
    retained: Cell<bool>,
}

fn page_end(addr: usize) -> LoadResult<usize> {
    addr.checked_next_multiple_of(PAGE)
        .ok_or_else(|| error(LoadErrorKind::IntegerOverflow))
}

impl ImageAllocator for AddressSpaceImageAllocator {
    type Allocation = AddressSpaceImageMapping;

    fn prepare_image(&mut self, layout: &ImageLayout) -> LoadResult<Self::Allocation> {
        let size = usize::try_from(layout.size()).map_err(|_| error(LoadErrorKind::OutOfBounds))?;
        let span = page_end(size)?;
        let align =
            usize::try_from(layout.align()).map_err(|_| error(LoadErrorKind::InvalidAlignment))?;
        let base = match layout.placement() {
            Placement::Fixed(range) => usize::try_from(range.start().get())
                .map_err(|_| error(LoadErrorKind::OutOfBounds))?,
            Placement::Anywhere => self
                .aspace
                .find_free_range(span, align.max(PAGE))
                .ok_or_else(|| error(LoadErrorKind::OutOfMemory))?,
        };
        if !base.is_multiple_of(PAGE)
            || base
                .checked_add(span)
                .is_none_or(|end| end > self.aspace.user_end())
            || self.sources.is_empty()
        {
            return Err(error(LoadErrorKind::IncorrectLayout));
        }
        // Disjoint byte ranges on one hardware page must agree on its access.
        for pair in layout.segments().windows(2) {
            let end = pair[0].allocation_offset().value() + pair[0].memory_size();
            if page_end(end as usize)? > pair[1].allocation_offset().value() as usize
                && pair[0].permissions() != pair[1].permissions()
            {
                return Err(error(LoadErrorKind::PermissionConflict));
            }
        }
        let source = self.sources.remove(0);
        Ok(AddressSpaceImageMapping {
            aspace: self.aspace.clone(),
            backing: Arc::new(ImageBacking {
                base,
                source,
                extents: Vec::new(),
            }),
            regions: alloc::vec![ImageRegion {
                range: 0..span,
                flags: MemFlags::USER | MemFlags::READ | MemFlags::WRITE,
            }],
            size,
            align: layout.align(),
            retained: Cell::new(false),
        })
    }
}

impl AddressSpaceImageMapping {
    /// Publish this allocation's VMAs into the address space.
    ///
    /// Must run after the loader has finalized segment permissions and before
    /// the address space becomes visible to a user thread.
    pub(crate) fn install(&self) -> LoadResult<()> {
        let base = self.backing.base;
        self.aspace
            .install_image(base, self.regions.clone(), self.backing.clone())
            .map_err(|_| error(LoadErrorKind::IncorrectLayout))
    }

    /// Leave this installed image with its address space.
    ///
    /// The VMAs installed by [`Self::install`] hold the backing, so the address
    /// space owns the image from here on. After this call, dropping the mapping
    /// keeps those VMAs and releases the mapping's own address-space and backing
    /// references instead of retiring the VMAs.
    pub(crate) fn retain_installed(&self) {
        self.retained.set(true);
    }
}

impl Drop for AddressSpaceImageMapping {
    fn drop(&mut self) {
        // Drop must not allocate or panic. Only VMAs referring to this exact
        // backing are released, never a newer mapping at the same addresses.
        if !self.retained.get() {
            self.aspace.release_image_backing(&self.backing);
        }
    }
}

impl AddressSpaceImageMapping {
    fn range(
        &self,
        offset: AllocationOffset,
        len: u64,
        access: MemFlags,
    ) -> LoadResult<Range<usize>> {
        let end = offset.checked_add(len)?.value();
        if end > self.size as u64 {
            return Err(error(LoadErrorKind::OutOfBounds));
        }
        let range = offset.value() as usize..end as usize;
        if !range.is_empty()
            && self.regions.iter().any(|r| {
                r.range.start < range.end && range.start < r.range.end && !r.flags.contains(access)
            })
        {
            return Err(error(LoadErrorKind::PermissionConflict));
        }
        Ok(range)
    }

    fn record(&mut self, range: Range<usize>, contents: Contents) -> LoadResult<()> {
        if !range.is_empty() {
            let backing = Arc::get_mut(&mut self.backing)
                .expect("the loader owns the backing until it is installed");
            backing
                .extents
                .try_reserve(1)
                .map_err(|_| error(LoadErrorKind::OutOfMemory))?;
            backing.extents.push(Extent { range, contents });
        }
        Ok(())
    }

    fn split_at(&mut self, offset: usize) {
        if let Some(i) = self
            .regions
            .iter()
            .position(|r| r.range.start < offset && offset < r.range.end)
        {
            let mut tail = self.regions[i].clone();
            self.regions[i].range.end = offset;
            tail.range.start = offset;
            self.regions.insert(i + 1, tail);
        }
    }
}

impl ImageMapping for AddressSpaceImageMapping {
    fn base(&self) -> TargetAddress {
        TargetAddress::new(self.backing.base as u64)
    }
    fn len(&self) -> u64 {
        self.size as u64
    }
    fn align(&self) -> u64 {
        self.align
    }
    fn protection_level(&self) -> ProtectionLevel {
        ProtectionLevel::HardwareEnforced
    }

    fn initialize_segment(
        &mut self,
        _reader: &dyn ElfReader,
        offset: AllocationOffset,
        file_offset: u64,
        file_len: u64,
        memory_len: u64,
    ) -> LoadResult<()> {
        self.range(offset, memory_len, MemFlags::WRITE)?;
        let source_len = self.backing.source.len()?;
        if file_len > memory_len
            || file_offset
                .checked_add(file_len)
                .is_none_or(|end| end > source_len)
        {
            return Err(error(LoadErrorKind::OutOfBounds));
        }
        let range = self.range(offset, file_len, MemFlags::WRITE)?;
        self.record(range, Contents::File(file_offset))
    }

    fn read(&self, offset: AllocationOffset, dst: &mut [u8]) -> LoadResult<()> {
        let range = self.range(offset, dst.len() as u64, MemFlags::READ)?;
        self.backing.read(self.backing.base + range.start, dst)
    }
    fn write(&mut self, offset: AllocationOffset, bytes: &[u8]) -> LoadResult<()> {
        let range = self.range(offset, bytes.len() as u64, MemFlags::WRITE)?;
        let mut data = Vec::new();
        data.try_reserve_exact(bytes.len())
            .map_err(|_| error(LoadErrorKind::OutOfMemory))?;
        data.extend_from_slice(bytes);
        self.record(range, Contents::Bytes(data))
    }
    fn zero(&mut self, offset: AllocationOffset, len: u64) -> LoadResult<()> {
        let range = self.range(offset, len, MemFlags::WRITE)?;
        self.record(range, Contents::Zero)
    }
    fn set_permissions(
        &mut self,
        offset: AllocationOffset,
        len: u64,
        permissions: MemoryPermissions,
    ) -> LoadResult<()> {
        let range = self.range(offset, len, MemFlags::empty())?;
        if range.is_empty() {
            return Ok(());
        }
        let lo = range.start & !(PAGE - 1);
        let hi = page_end(range.end)?;
        let mut flags = MemFlags::USER;
        for (perm, flag) in [
            (MemoryPermissions::READ, MemFlags::READ),
            (MemoryPermissions::WRITE, MemFlags::WRITE),
            (MemoryPermissions::EXECUTE, MemFlags::EXECUTE),
        ] {
            if permissions.contains(perm) {
                flags |= flag;
            }
        }
        if permissions != MemoryPermissions::NONE
            && (!flags.contains(MemFlags::READ)
                || flags.contains(MemFlags::WRITE | MemFlags::EXECUTE))
        {
            return Err(error(LoadErrorKind::PermissionConflict));
        }
        self.regions
            .try_reserve(2)
            .map_err(|_| error(LoadErrorKind::OutOfMemory))?;
        self.split_at(lo);
        self.split_at(hi);
        for region in &mut self.regions {
            if lo <= region.range.start && region.range.end <= hi {
                region.flags = flags;
            }
        }
        Ok(())
    }
}

/// No executable leaf exists during sealing. The pager synchronizes the direct
/// map alias after filling each executable frame, before publishing its PTE.
pub struct FaultTimeCodeCache;
impl CodeCache for FaultTimeCodeCache {
    fn synchronize(&mut self, _: TargetRange) -> LoadResult<()> {
        Ok(())
    }
}
