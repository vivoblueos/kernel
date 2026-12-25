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

//! Checked program headers and read-only planning of executable image layouts.

use super::plan::PlannedImage;
use crate::{
    elf::{
        read_dynamic, DynamicInfo, ElfClass, ElfHeaderInfo, ElfType, FileRange, LoadSegmentInfo,
        ProgramHeaderInfo,
    },
    error::{ErrorContext, HeaderField, LoadErrorKind, LoadStage, ProgramHeaderField},
    memory::{AllocationOffset, MemoryPermissions, TargetAddress, TargetRange},
    reader::ElfReader,
    LoadError, LoadPurpose, LoadRequest, LoadResult,
};
use alloc::{ffi::CString, vec::Vec};
use goblin::elf::program_header::{PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_RELRO, PT_INTERP, PT_LOAD};

// PT_INTERP holds a NUL-terminated pathname, including its final NUL in p_filesz.
const MAX_INTERPRETER_PATH: u64 = 4096;

// TODO: Remove this intermediate Layout once planning can build PlannedImage
// directly from the validated PT_LOAD segments.
struct Layout {
    segments: Vec<LoadSegmentInfo>,
    image_range: TargetRange,
    max_alignment: u64,
}

/// Checked file metadata; image layout and backing have not been prepared yet.
#[must_use = "retain the inspected image for the next loading stage"]
pub(crate) struct InspectedImage<R: ElfReader> {
    pub(super) reader: R,
    pub(super) request: LoadRequest,
    pub(super) header: ElfHeaderInfo,
    pub(super) program_headers: Vec<ProgramHeaderInfo>,
}

impl<R: ElfReader> InspectedImage<R> {
    pub(crate) const fn header(&self) -> &ElfHeaderInfo {
        &self.header
    }

    pub(crate) fn program_headers(&self) -> &[ProgramHeaderInfo] {
        &self.program_headers
    }

    pub(crate) fn interpreter_path(&self) -> LoadResult<Option<CString>> {
        let mut interpreters = self
            .program_headers
            .iter()
            .enumerate()
            .filter(|(_, header)| header.r#type() == PT_INTERP);
        let Some((index, header)) = interpreters.next() else {
            return Ok(None);
        };
        // PT_INTERP must be unique. Resolve this before reading either path.
        if let Some((duplicate, _)) = interpreters.next() {
            return Err(LoadError::program_header(
                duplicate as u16,
                ProgramHeaderField::Type,
                u64::from(PT_INTERP),
                LoadErrorKind::BadElf,
            ));
        }
        let len = header.file_size();
        let invalid = || {
            LoadError::program_header(
                index as u16,
                ProgramHeaderField::FileRange,
                len,
                LoadErrorKind::BadElf,
            )
        };
        if !(2..=MAX_INTERPRETER_PATH).contains(&len) {
            return Err(invalid());
        }
        let mut path = Vec::new();
        path.try_reserve_exact(len as usize)
            .map_err(|_| LoadError::new(LoadErrorKind::OutOfMemory, ErrorContext::None))?;
        path.resize(len as usize, 0);
        self.reader.read_exact_at(header.file_offset(), &mut path)?;
        CString::from_vec_with_nul(path)
            .map(Some)
            .map_err(|_| invalid())
    }

    /// Plan local relocation without imposing the backing store's granularity.
    pub(crate) fn plan(self) -> LoadResult<PlannedImage<R>> {
        self.plan_layout(1)
            .and_then(|layout| {
                let phdr = self.find_program_headers(&layout)?;
                let (dynamic, relro) = self.local_metadata(&layout.segments)?;
                Ok(self.into_plan(layout, phdr, dynamic, relro))
            })
            .map_err(|error| error.at_stage(LoadStage::Plan))
    }

    /// Plan the main executable whose headers the interpreter will read.
    pub(crate) fn plan_for_interpreter(self, page_size: u64) -> LoadResult<PlannedImage<R>> {
        let word_size = match self.header.class() {
            ElfClass::Elf32 => 4,
            ElfClass::Elf64 => 8,
        };
        // A PIE's load bias must also preserve AT_PHDR alignment.
        self.plan_layout(page_size.max(word_size))
            .and_then(|layout| {
                let phdr = self.require_program_headers(&layout, word_size)?;
                Ok(self.into_plan(layout, Some(phdr), None, None))
            })
            .map_err(|error| error.at_stage(LoadStage::Plan))
    }

    pub(crate) fn plan_as_interpreter(self, page_size: u64) -> LoadResult<PlannedImage<R>> {
        self.plan_layout(page_size)
            .map(|layout| self.into_plan(layout, None, None, None))
            .map_err(|error| error.at_stage(LoadStage::Plan))
    }

    // TODO: Move page rounding to the paged backend's ImageAllocator::prepare_image.
    // Use page_size here only for the interpreter ABI's offset/VA congruence
    // check. Keep p_align and AT_PHDR alignment checks in the loader.
    fn plan_layout(&self, segment_alignment: u64) -> LoadResult<Layout> {
        if !segment_alignment.is_power_of_two() {
            return Err(LoadError::new(
                LoadErrorKind::InvalidAlignment,
                ErrorContext::None,
            ));
        }
        let shared = self.request.purpose() == LoadPurpose::SharedObject;
        if shared && self.header.r#type() != ElfType::Dyn {
            return Err(LoadError::new(
                LoadErrorKind::Unsupported,
                ErrorContext::HeaderField {
                    field: HeaderField::Type,
                    value: self.header.r#type().into(),
                },
            ));
        }
        // Empty PT_LOAD entries were counted during inspection, but contribute
        // no mapping, permissions or alignment to the executable layout.
        let count = self
            .program_headers
            .iter()
            .filter(|header| header.r#type() == PT_LOAD && header.memory_size() != 0)
            .count();
        if count == 0 {
            return Err(LoadError::new(LoadErrorKind::BadElf, ErrorContext::None));
        }
        let mut segments = Vec::new();
        segments
            .try_reserve_exact(count)
            .map_err(|_| LoadError::new(LoadErrorKind::OutOfMemory, ErrorContext::None))?;
        let mut max_alignment = 1;
        for (index, header) in self.program_headers.iter().enumerate() {
            if header.r#type() != PT_LOAD || header.memory_size() == 0 {
                continue;
            }
            // The table count is a u16 and was bounded during admission.
            let index = index as u16;
            let alignment = match header.align() {
                0 | 1 => 1,
                value if value.is_power_of_two() => value,
                value => {
                    return Err(LoadError::program_header(
                        index,
                        ProgramHeaderField::Align,
                        value,
                        LoadErrorKind::InvalidAlignment,
                    ))
                }
            }
            .max(segment_alignment);
            self.request.limits().check_segment_alignment(alignment)?;
            if header.file_offset() % alignment != header.vaddr().get() % alignment {
                return Err(LoadError::program_header(
                    index,
                    ProgramHeaderField::Align,
                    alignment,
                    LoadErrorKind::BadElf,
                ));
            }
            check_target_range(
                TargetRange::new(header.vaddr(), header.memory_size()),
                self.header.class(),
            )?;
            let permissions = segment_permissions(index, header.flags())?;
            max_alignment = max_alignment.max(alignment);
            segments.push(LoadSegmentInfo::new(
                index,
                FileRange::new(header.file_offset(), header.file_size()),
                header.vaddr(),
                header.memory_size(),
                alignment,
                permissions,
            ));
        }

        segments.sort_unstable_by_key(|segment| segment.vaddr());
        for pair in segments.windows(2) {
            if TargetRange::new(pair[0].vaddr(), pair[0].memory_size())
                .overlaps(TargetRange::new(pair[1].vaddr(), pair[1].memory_size()))
            {
                return Err(LoadError::program_header(
                    pair[1].index(),
                    ProgramHeaderField::VirtualRange,
                    pair[1].vaddr().get(),
                    LoadErrorKind::BadElf,
                ));
            }
        }
        // Nonempty, sorted, disjoint segments have their greatest end last.
        // TODO: AddressSpaceImageAllocator currently backs this entire span,
        // including holes. Reserve the virtual span but back only pages covered
        // by PT_LOAD memory ranges, including BSS.
        let start = segments[0].vaddr().align_down(max_alignment)?;
        let last = &segments[segments.len() - 1];
        let end = last
            .vaddr()
            .checked_add(last.memory_size())?
            .align_up(max_alignment)?;
        let image_range = TargetRange::new(start, end.checked_sub(start)?);
        check_target_range(image_range, self.header.class())?;
        self.request.limits().check_image_span(image_range.len())?;

        let entry = TargetAddress::new(self.header.entry());
        // Executable roots require an entry; a DSO can legitimately omit it.
        if entry.get() == 0 && !shared {
            return Err(LoadError::new(
                LoadErrorKind::BadElf,
                ErrorContext::HeaderField {
                    field: HeaderField::Entry,
                    value: 0,
                },
            ));
        }
        if entry.get() != 0 {
            let instruction_size = self.request.target().instruction_size();
            if !entry.get().is_multiple_of(instruction_size) {
                return Err(LoadError::new(
                    LoadErrorKind::InvalidAlignment,
                    ErrorContext::TargetRange {
                        start: entry,
                        len: instruction_size,
                        align: instruction_size,
                    },
                ));
            }
            if !segments.iter().any(|segment| {
                segment.permissions().contains(MemoryPermissions::EXECUTE)
                    && TargetRange::new(segment.vaddr(), segment.memory_size())
                        .contains_span(entry, instruction_size)
            }) {
                return Err(LoadError::new(
                    LoadErrorKind::PermissionConflict,
                    ErrorContext::TargetRange {
                        start: entry,
                        len: instruction_size,
                        align: instruction_size,
                    },
                ));
            }
        }

        Ok(Layout {
            segments,
            image_range,
            max_alignment,
        })
    }

    fn into_plan(
        self,
        layout: Layout,
        phdr_offset: Option<AllocationOffset>,
        dynamic: Option<DynamicInfo>,
        relro: Option<TargetRange>,
    ) -> PlannedImage<R> {
        PlannedImage {
            reader: self.reader,
            request: self.request,
            header: self.header,
            phdr_offset,
            segments: layout.segments,
            dynamic,
            relro,
            image_range: layout.image_range,
            max_alignment: layout.max_alignment,
        }
    }

    /// Only readable file bytes can supply the table. Exclude BSS and padding.
    fn find_program_headers(&self, layout: &Layout) -> LoadResult<Option<AllocationOffset>> {
        let start = self.header.program_header_offset();
        let len = u64::from(self.header.program_header_entry_size())
            * u64::from(self.header.program_header_count());
        for segment in &layout.segments {
            let file = segment.file_range();
            if segment.permissions().contains(MemoryPermissions::READ)
                && let Some(offset) = start.checked_sub(file.offset())
                && offset <= file.len()
                && len <= file.len() - offset
            {
                let address = segment.vaddr().checked_add(offset)?;
                return Ok(Some(AllocationOffset::new(
                    address.checked_sub(layout.image_range.start())?,
                )));
            }
        }
        Ok(None)
    }

    fn require_program_headers(
        &self,
        layout: &Layout,
        word_size: u64,
    ) -> LoadResult<AllocationOffset> {
        let error = |kind| {
            LoadError::new(
                kind,
                ErrorContext::HeaderField {
                    field: HeaderField::ProgramHeaderTable,
                    value: self.header.program_header_offset(),
                },
            )
        };
        let offset = self
            .find_program_headers(layout)?
            .ok_or_else(|| error(LoadErrorKind::BadElf))?;
        let address = layout.image_range.start().checked_add(offset.value())?;
        if !address.get().is_multiple_of(word_size) {
            return Err(error(LoadErrorKind::InvalidAlignment));
        }
        Ok(offset)
    }

    // Only local relocation needs dynamic tables or a range to seal. An
    // interpreter handles both, including RELRO rounded to its page size.
    fn local_metadata(
        &self,
        segments: &[LoadSegmentInfo],
    ) -> LoadResult<(Option<DynamicInfo>, Option<TargetRange>)> {
        // Local relocation consumes one dynamic table and seals one RELRO range.
        let mut dynamic_header = None;
        let mut relro_header = None;
        for (index, header) in self.program_headers.iter().enumerate() {
            let (slot, field) = match header.r#type() {
                PT_DYNAMIC => (&mut dynamic_header, ProgramHeaderField::DuplicateDynamic),
                PT_GNU_RELRO => (&mut relro_header, ProgramHeaderField::DuplicateRelro),
                _ => continue,
            };
            if slot.replace(header).is_some() {
                return Err(LoadError::program_header(
                    index as u16,
                    field,
                    u64::from(header.r#type()),
                    LoadErrorKind::BadElf,
                ));
            }
        }
        let relro =
            relro_header.map(|header| TargetRange::new(header.vaddr(), header.memory_size()));
        if let Some(relro) = relro
            && !segments.iter().any(|segment| {
                segment.permissions().contains(MemoryPermissions::WRITE)
                    && TargetRange::new(segment.vaddr(), segment.memory_size())
                        .contains_span(relro.start(), relro.len())
            })
        {
            return Err(LoadError::new(
                LoadErrorKind::PermissionConflict,
                ErrorContext::TargetRange {
                    start: relro.start(),
                    len: relro.len(),
                    align: 0,
                },
            ));
        }
        let shared = self.request.purpose() == LoadPurpose::SharedObject;
        if shared && dynamic_header.is_none() {
            return Err(LoadError::program_header(
                0,
                ProgramHeaderField::Type,
                u64::from(PT_DYNAMIC),
                LoadErrorKind::BadElf,
            ));
        }
        let dynamic = dynamic_header
            .map(|header| {
                read_dynamic(
                    &self.reader,
                    header,
                    segments,
                    self.request.target(),
                    self.request.limits(),
                )
            })
            .transpose()?;
        if shared && let Some(info) = &dynamic {
            info.check_shared_object()?;
        }
        Ok((dynamic, relro))
    }
}

fn segment_permissions(index: u16, flags: u32) -> LoadResult<MemoryPermissions> {
    // The page backend requires READ for writable or executable mappings.
    // Reject W+X before any bytes are copied, also on logical-only backends.
    if flags & PF_R == 0 || flags & (PF_W | PF_X) == (PF_W | PF_X) {
        return Err(LoadError::program_header(
            index,
            ProgramHeaderField::Permissions,
            u64::from(flags),
            LoadErrorKind::PermissionConflict,
        ));
    }
    let mut permissions = MemoryPermissions::READ;
    if flags & PF_W != 0 {
        permissions = permissions.bitor(MemoryPermissions::WRITE);
    }
    if flags & PF_X != 0 {
        permissions = permissions.bitor(MemoryPermissions::EXECUTE);
    }
    Ok(permissions)
}

fn check_target_range(range: TargetRange, class: ElfClass) -> LoadResult<()> {
    let end = range.end()?;
    if class == ElfClass::Elf32
        && (range.start().get() > u64::from(u32::MAX) || end.get() > u64::from(u32::MAX))
    {
        return Err(LoadError::new(
            LoadErrorKind::OutOfBounds,
            ErrorContext::TargetRange {
                start: range.start(),
                len: range.len(),
                align: 0,
            },
        ));
    }
    Ok(())
}
