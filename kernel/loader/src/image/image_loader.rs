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

use crate::{
    elf::{ElfClass, ElfHeaderInfo, ElfType, ELF32_HEADER_SIZE, ELF64_HEADER_SIZE, ELF_IDENT_SIZE},
    error::{ErrorContext, HeaderField, LoadErrorKind, LoadStage},
    image::admit::AdmittedImage,
    reader::ElfReader,
    ElfMachine, ElfTarget, LoadError, LoadLimits, LoadRequest, LoadResult,
};

/// Begin read-only ELF validation using any positional reader.
#[must_use = "consume the loader with admit() to validate the ELF header"]
pub(crate) struct ImageLoader<R: ElfReader> {
    reader: R,
    request: LoadRequest,
}

impl<R: ElfReader> ImageLoader<R> {
    #[inline]
    pub const fn new(reader: R, request: LoadRequest) -> Self {
        Self { reader, request }
    }

    /// Validate the ELF header and bound the program-header table before inspection.
    pub fn admit(self) -> LoadResult<AdmittedImage<R>> {
        self.admit_inner()
            .map_err(|error| error.at_stage(LoadStage::Admit))
    }

    fn admit_inner(self) -> LoadResult<AdmittedImage<R>> {
        let file_len = self.reader.len()?;
        self.request.limits().check_file_len(file_len)?;

        // Keep the original identification bytes. OSABI and ABI version are
        // runtime metadata and do not determine the file or mapping layout.
        let mut bytes = [0; ELF64_HEADER_SIZE];
        let (ident, rest) = bytes.split_first_chunk_mut::<ELF_IDENT_SIZE>().unwrap();
        self.reader.read_exact_at(0, ident)?;
        let (class, endian) = ElfHeaderInfo::decode_ident(ident)?;
        let header_size = match class {
            ElfClass::Elf32 => ELF32_HEADER_SIZE,
            ElfClass::Elf64 => ELF64_HEADER_SIZE,
        };
        self.reader.read_exact_at(
            ELF_IDENT_SIZE as u64,
            &mut rest[..header_size - ELF_IDENT_SIZE],
        )?;
        let header = ElfHeaderInfo::decode(&bytes[..header_size], class, endian)?;
        check_header(&header, self.request.target())?;
        validate_program_header_table(&header, self.request.limits(), file_len)?;
        Ok(AdmittedImage::new(
            self.reader,
            header,
            self.request,
            file_len,
        ))
    }
}

fn unsupported_header(field: HeaderField, value: impl Into<u64>) -> LoadError {
    LoadError::new(
        LoadErrorKind::Unsupported,
        ErrorContext::HeaderField {
            field,
            value: value.into(),
        },
    )
}

fn check_header(header: &ElfHeaderInfo, target: ElfTarget) -> LoadResult<()> {
    if !matches!(header.r#type(), ElfType::Dyn | ElfType::Exec) {
        return Err(unsupported_header(HeaderField::Type, header.r#type()));
    }
    if header.class() != target.class() {
        return Err(unsupported_header(HeaderField::Class, header.class()));
    }
    if header.endian() != target.endian() {
        return Err(unsupported_header(HeaderField::Endian, header.endian()));
    }
    if header.machine() != target.machine() {
        return Err(unsupported_header(HeaderField::Machine, header.machine()));
    }
    // Native startup uses a6 and the syscall trap reads a7. The E ABI
    // excludes both from its argument registers.
    // TODO: Revisit this policy when the runtime supports the E ABI.
    const EF_RISCV_RVE: u32 = 0x8;
    if target.machine() == ElfMachine::Riscv && header.flags() & EF_RISCV_RVE != 0 {
        return Err(unsupported_header(HeaderField::Flags, header.flags()));
    }
    // PN_XNUM requires the real count from section header zero.
    if header.program_header_count() == u16::MAX {
        return Err(unsupported_header(
            HeaderField::ProgramHeaderCount,
            header.program_header_count(),
        ));
    }
    Ok(())
}

fn validate_program_header_table(
    header: &ElfHeaderInfo,
    limits: &LoadLimits,
    file_len: u64,
) -> LoadResult<()> {
    limits.check_program_header_count(header.program_header_count())?;

    let header_size = match header.class() {
        ElfClass::Elf32 => ELF32_HEADER_SIZE,
        ElfClass::Elf64 => ELF64_HEADER_SIZE,
    };
    if header.program_header_count() != 0 && header.program_header_offset() < header_size as u64 {
        return Err(bad_header(
            HeaderField::ProgramHeaderTable,
            header.program_header_offset(),
        ));
    }

    let table_len = u64::from(header.program_header_entry_size())
        .checked_mul(u64::from(header.program_header_count()))
        .ok_or_else(|| {
            LoadError::new(
                LoadErrorKind::IntegerOverflow,
                ErrorContext::HeaderField {
                    field: HeaderField::ProgramHeaderTable,
                    value: header.program_header_offset(),
                },
            )
        })?;
    let table_end = header
        .program_header_offset()
        .checked_add(table_len)
        .ok_or_else(|| {
            LoadError::new(
                LoadErrorKind::IntegerOverflow,
                ErrorContext::FileRange {
                    offset: header.program_header_offset(),
                    len: table_len,
                    file_len,
                },
            )
        })?;
    if table_end > file_len {
        return Err(LoadError::new(
            LoadErrorKind::OutOfBounds,
            ErrorContext::FileRange {
                offset: header.program_header_offset(),
                len: table_len,
                file_len,
            },
        ));
    }
    Ok(())
}

fn bad_header(field: HeaderField, value: u64) -> LoadError {
    LoadError::new(
        LoadErrorKind::BadElf,
        ErrorContext::HeaderField { field, value },
    )
}
