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

//! Program-header inspection without mapping or writing image backing.

use alloc::vec::Vec;
use goblin::elf::program_header::{PF_X, PT_GNU_STACK, PT_INTERP, PT_LOAD, PT_PHDR};

use super::inspect::InspectedImage;
use crate::{
    elf::{ElfHeaderInfo, ProgramHeaderInfo, ELF64_PROGRAM_HEADER_SIZE},
    error::{ErrorContext, LoadErrorKind, LoadStage, ProgramHeaderField},
    reader::ElfReader,
    LoadError, LoadRequest, LoadResult,
};

/// An admitted ELF header retaining its reader for program-header inspection.
#[must_use = "consume the admitted image with inspect() to validate program headers"]
pub(crate) struct AdmittedImage<R: ElfReader> {
    reader: R,
    header: ElfHeaderInfo,
    request: LoadRequest,
    file_len: u64,
}

impl<R: ElfReader> AdmittedImage<R> {
    pub(crate) const fn new(
        reader: R,
        header: ElfHeaderInfo,
        request: LoadRequest,
        file_len: u64,
    ) -> Self {
        Self {
            reader,
            header,
            request,
            file_len,
        }
    }

    pub(crate) const fn header(&self) -> &ElfHeaderInfo {
        &self.header
    }

    pub fn inspect(self) -> LoadResult<InspectedImage<R>> {
        self.inspect_inner()
            .map_err(|error| error.at_stage(LoadStage::Inspect))
    }

    fn inspect_inner(self) -> LoadResult<InspectedImage<R>> {
        let count = self.header.program_header_count();
        let mut program_headers: Vec<ProgramHeaderInfo> = Vec::new();
        program_headers
            .try_reserve_exact(usize::from(count))
            .map_err(|_| LoadError::new(LoadErrorKind::OutOfMemory, ErrorContext::None))?;
        let entry_size = usize::from(self.header.program_header_entry_size());
        let mut raw = [0; ELF64_PROGRAM_HEADER_SIZE];
        let mut seen_phdr = false;
        let mut seen_stack = false;
        let mut load_segment_count = 0usize;

        for index in 0..count {
            // Admission checked this complete table's extent and entry size.
            let offset = self.header.program_header_offset()
                + u64::from(index) * u64::from(self.header.program_header_entry_size());
            self.reader.read_exact_at(offset, &mut raw[..entry_size])?;
            let header = ProgramHeaderInfo::decode(
                &raw[..entry_size],
                self.header.class(),
                self.header.endian(),
            )?;
            let kind = header.r#type();

            let duplicate = |field| {
                LoadError::program_header(index, field, u64::from(kind), LoadErrorKind::BadElf)
            };
            match kind {
                PT_LOAD => {
                    // Empty PT_LOAD entries still consume the load-segment budget.
                    load_segment_count += 1;
                    self.request
                        .limits()
                        .check_load_segment_count(load_segment_count)?;
                    check_load_range(index, &header, self.file_len)?;
                }
                // Only the pathname bytes in the file are consumed.
                PT_INTERP => check_file_range(&header, self.file_len)?,
                PT_PHDR => {
                    if seen_phdr {
                        return Err(duplicate(ProgramHeaderField::DuplicatePhdr));
                    }
                    seen_phdr = true;
                }
                PT_GNU_STACK => {
                    if seen_stack {
                        return Err(duplicate(ProgramHeaderField::DuplicateStack));
                    }
                    seen_stack = true;
                    if header.flags() & PF_X != 0 {
                        return Err(LoadError::program_header(
                            index,
                            ProgramHeaderField::ExecutableStack,
                            u64::from(header.flags()),
                            LoadErrorKind::PermissionConflict,
                        ));
                    }
                }
                // Leave other headers to the runtime that consumes them.
                _ => {}
            }
            program_headers.push(header);
        }

        Ok(InspectedImage {
            reader: self.reader,
            request: self.request,
            header: self.header,
            program_headers,
        })
    }
}

fn check_load_range(index: u16, header: &ProgramHeaderInfo, file_len: u64) -> LoadResult<()> {
    if header.file_size() > header.memory_size() {
        return Err(LoadError::program_header(
            index,
            ProgramHeaderField::FileRange,
            header.file_size(),
            LoadErrorKind::BadElf,
        ));
    }
    check_file_range(header, file_len)?;
    header
        .vaddr()
        .get()
        .checked_add(header.memory_size())
        .ok_or_else(|| {
            LoadError::program_header(
                index,
                ProgramHeaderField::VirtualRange,
                header.vaddr().get(),
                LoadErrorKind::IntegerOverflow,
            )
        })?;
    Ok(())
}

fn check_file_range(header: &ProgramHeaderInfo, file_len: u64) -> LoadResult<()> {
    let offset = header.file_offset();
    let len = header.file_size();
    let context = || ErrorContext::FileRange {
        offset,
        len,
        file_len,
    };
    let end = offset
        .checked_add(len)
        .ok_or_else(|| LoadError::new(LoadErrorKind::IntegerOverflow, context()))?;
    if end > file_len {
        return Err(LoadError::new(LoadErrorKind::OutOfBounds, context()));
    }
    Ok(())
}
