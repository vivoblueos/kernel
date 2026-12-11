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

//! Prepare ELF mappings without installing user PTEs. Keep the reader and
//! relocation writes alive in the VMAs so faults can reconstruct a single page.

use alloc::{sync::Arc, vec::Vec};
use core::{fmt, ops::Range};

use blueos_loader::{
    error::{ErrorContext, LoadErrorKind},
    memory::{
        AllocationOffset, ImageLayout, Placement, ProtectionLevel, TargetAddress, TargetRange,
    },
    profile, CodeCache, ElfReader, ImageAllocator, ImageMapping, LoadError, LoadRequest,
    LoadResult, MemoryPermissions,
};

use crate::mm::{address_space::AddressSpace, paging::PageFormat, MemFlags};

const PAGE: usize = crate::arch::page::PageEntry::PAGE_SIZE;

fn error(kind: LoadErrorKind) -> LoadError {
    LoadError::new(kind, ErrorContext::None)
}

type Source = Arc<dyn ElfReader + Send + Sync>;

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

struct Allocator<'a> {
    space: &'a AddressSpace,
    source: Source,
}

struct Mapping {
    backing: ImageBacking,
    regions: Vec<ImageRegion>,
    size: usize,
    align: u64,
}

fn page_end(addr: usize) -> LoadResult<usize> {
    addr.checked_next_multiple_of(PAGE)
        .ok_or_else(|| error(LoadErrorKind::IntegerOverflow))
}

impl ImageAllocator for Allocator<'_> {
    type Allocation = Mapping;

    fn prepare_image(&mut self, layout: &ImageLayout) -> LoadResult<Mapping> {
        let size = usize::try_from(layout.size()).map_err(|_| error(LoadErrorKind::OutOfBounds))?;
        let span = page_end(size)?;
        let align =
            usize::try_from(layout.align()).map_err(|_| error(LoadErrorKind::InvalidAlignment))?;
        let base = match layout.placement() {
            Placement::Fixed(range) => usize::try_from(range.start().get())
                .map_err(|_| error(LoadErrorKind::OutOfBounds))?,
            Placement::Anywhere => self
                .space
                .find_free_range(span, align.max(PAGE))
                .ok_or_else(|| error(LoadErrorKind::OutOfMemory))?,
        };
        if !base.is_multiple_of(PAGE)
            || base
                .checked_add(span)
                .is_none_or(|end| end > self.space.user_end())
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
        Ok(Mapping {
            backing: ImageBacking {
                base,
                source: self.source.clone(),
                extents: Vec::new(),
            },
            regions: alloc::vec![ImageRegion {
                range: 0..span,
                flags: MemFlags::USER | MemFlags::READ | MemFlags::WRITE
            }],
            size,
            align: layout.align(),
        })
    }
}

impl Mapping {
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
            self.backing
                .extents
                .try_reserve(1)
                .map_err(|_| error(LoadErrorKind::OutOfMemory))?;
            self.backing.extents.push(Extent { range, contents });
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

impl ImageMapping for Mapping {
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
struct FaultTimeCodeCache;
impl CodeCache for FaultTimeCodeCache {
    fn synchronize(&mut self, _: TargetRange) -> LoadResult<()> {
        Ok(())
    }
}

pub(crate) fn load_user_elf(
    space: &AddressSpace,
    reader: impl ElfReader + Send + Sync + 'static,
) -> LoadResult<usize> {
    let source: Source = Arc::new(reader);
    let image = blueos_loader::load_elf(
        source.as_ref(),
        LoadRequest::new(
            profile::LoadProfile::aarch64(),
            profile::LoadLimits::DEFAULT,
        ),
        Allocator {
            space,
            source: source.clone(),
        },
        &mut FaultTimeCodeCache,
    )?;
    let entry = image.entry().ok_or_else(|| error(LoadErrorKind::BadElf))?;
    let mapping = image.into_allocation();
    let base = mapping.backing.base;
    space
        .install_image(base, mapping.regions, Arc::new(mapping.backing))
        .map_err(|_| error(LoadErrorKind::IncorrectLayout))?;
    Ok(entry.get() as usize)
}
