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

use alloc::vec::Vec;
use blueos_test_macro::test;
use core::cell::Cell;
use goblin::elf::{
    header::{
        EI_ABIVERSION, EI_CLASS, EI_DATA, EI_OSABI, EI_VERSION, ELFDATA2MSB, ELFOSABI_FREEBSD,
        ELFOSABI_GNU, ELFOSABI_NONE, EM_AARCH64, EM_RISCV, ET_DYN, ET_EXEC, ET_REL,
    },
    program_header::{
        PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_EH_FRAME, PT_GNU_RELRO, PT_GNU_STACK, PT_INTERP,
        PT_LOAD, PT_NOTE, PT_NULL, PT_PHDR, PT_SHLIB, PT_TLS,
    },
    Elf,
};

use super::{
    fixture::{ElfFixtureBuilder, ProgramHeaderFixture},
    support::SliceElfReader,
    TARGETS,
};
use crate::{
    elf::{ElfHeaderInfo, ElfType, ELF_IDENT_SIZE},
    error::{ErrorContext, HeaderField, LimitKind, LoadErrorKind, LoadStage, ProgramHeaderField},
    image::ImageLoader,
    memory::TargetAddress,
    reader::ElfReader,
    ElfClass, ElfData, ElfMachine, ElfTarget, LoadError, LoadLimits, LoadRequest, LoadResult,
};

fn fixture(target: ElfTarget, elf_type: u16) -> ElfFixtureBuilder {
    let machine = match target.machine() {
        ElfMachine::Riscv => EM_RISCV,
        ElfMachine::Aarch64 => EM_AARCH64,
        ElfMachine::Other(machine) => machine,
    };
    match target.class() {
        ElfClass::Elf32 => ElfFixtureBuilder::elf32(machine, elf_type),
        ElfClass::Elf64 => ElfFixtureBuilder::elf64(machine, elf_type),
    }
}

fn loader(bytes: &[u8], target: ElfTarget) -> ImageLoader<SliceElfReader<'_>> {
    ImageLoader::new(
        SliceElfReader::new(bytes),
        LoadRequest::new(target, LoadLimits::DEFAULT),
    )
}

fn failure<T>(result: LoadResult<T>) -> LoadError {
    match result {
        Err(error) => error,
        Ok(_) => panic!("invalid ELF accepted"),
    }
}

fn assert_error(error: &LoadError, stage: LoadStage, kind: LoadErrorKind) {
    assert_eq!(error.stage(), Some(stage), "{error:?}");
    assert_eq!(error.kind(), kind, "{error:?}");
}

fn assert_header_error(
    bytes: &[u8],
    target: ElfTarget,
    kind: LoadErrorKind,
    expected: HeaderField,
) {
    let error = failure(loader(bytes, target).admit());
    assert_error(&error, LoadStage::Admit, kind);
    assert!(
        matches!(error.context(), ErrorContext::HeaderField { field, .. } if *field == expected),
        "{error:?}"
    );
}

#[test]
fn admission_accepts_dyn_and_exec_for_all_public_targets() {
    for target in TARGETS {
        for elf_type in [ET_DYN, ET_EXEC] {
            let bytes = fixture(target, elf_type).with_entry(0x8123_4560).build();
            let admitted = loader(&bytes, target).admit().unwrap();
            let header = admitted.header();
            assert_eq!(header.class(), target.class());
            assert_eq!(header.endian(), target.endian());
            assert_eq!(header.machine(), target.machine());
            assert_eq!(u64::from(header.r#type()), u64::from(elf_type));
            assert_eq!(header.entry(), 0x8123_4560);
            assert_eq!(header.program_header_count(), 0);
            assert!(admitted.inspect().unwrap().program_headers().is_empty());
        }
    }
}

#[test]
fn admission_leaves_osabi_and_abi_version_to_the_runtime() {
    for target in TARGETS {
        for elf_type in [ET_DYN, ET_EXEC] {
            for osabi in [ELFOSABI_NONE, ELFOSABI_GNU, ELFOSABI_FREEBSD, u8::MAX] {
                for version in [0, 1, u8::MAX] {
                    let mut bytes = fixture(target, elf_type).build();
                    bytes[EI_OSABI] = osabi;
                    bytes[EI_ABIVERSION] = version;
                    loader(&bytes, target).admit().unwrap().inspect().unwrap();
                }
            }
        }
    }
}

#[test]
fn elf_header_decoding_preserves_unrecognized_image_types() {
    for target in TARGETS {
        let bytes = fixture(target, ET_REL).build();
        let ident = bytes[..ELF_IDENT_SIZE].try_into().unwrap();
        let (class, endian) = ElfHeaderInfo::decode_ident(&ident).unwrap();
        let header = ElfHeaderInfo::decode(&bytes, class, endian).unwrap();
        assert_eq!(header.r#type(), ElfType::Other(ET_REL));
        assert_header_error(
            &bytes,
            target,
            LoadErrorKind::Unsupported,
            HeaderField::Type,
        );
    }
}

#[test]
fn admission_reports_invalid_ident_fields() {
    for (offset, value, kind, field) in [
        (0, 0, LoadErrorKind::BadElf, HeaderField::Magic),
        (EI_CLASS, 0, LoadErrorKind::BadElf, HeaderField::Class),
        (EI_DATA, 0, LoadErrorKind::BadElf, HeaderField::Endian),
        (EI_VERSION, 0, LoadErrorKind::BadElf, HeaderField::Version),
    ] {
        let mut bytes = fixture(ElfTarget::RISCV64, ET_DYN).build();
        bytes[offset] = value;
        assert_header_error(&bytes, ElfTarget::RISCV64, kind, field);
    }
}

#[test]
fn admission_rejects_truncated_ident_and_headers() {
    for target in TARGETS {
        let bytes = fixture(target, ET_DYN).build();
        for len in [0, 15, 16, bytes.len() - 1] {
            let error = failure(loader(&bytes[..len], target).admit());
            assert_error(&error, LoadStage::Admit, LoadErrorKind::OutOfBounds);
            let expected = if len < ELF_IDENT_SIZE {
                0
            } else {
                ELF_IDENT_SIZE as u64
            };
            assert!(
                matches!(error.context(), ErrorContext::FileRange { offset, file_len, .. } if *offset == expected && *file_len == len as u64)
            );
        }
    }
}

#[test]
fn admission_rejects_extended_program_header_numbering() {
    for target in TARGETS {
        let mut bytes = fixture(target, ET_DYN).build();
        let count_offset = if target.class() == ElfClass::Elf32 {
            44
        } else {
            56
        };
        bytes[count_offset..count_offset + 2].copy_from_slice(&u16::MAX.to_le_bytes());
        // Even a permissive count limit must not interpret PN_XNUM literally.
        let request = LoadRequest::new(
            target,
            LoadLimits::DEFAULT
                .with_max_file_len(u64::MAX)
                .with_max_program_headers(u16::MAX),
        );
        let error = failure(ImageLoader::new(SliceElfReader::new(&bytes), request).admit());
        assert_error(&error, LoadStage::Admit, LoadErrorKind::Unsupported);
        assert!(matches!(
            error.context(),
            ErrorContext::HeaderField {
                field: HeaderField::ProgramHeaderCount,
                value: 65535
            }
        ));
    }
}

#[test]
fn admission_checks_version_and_structure_sizes_for_both_classes() {
    for target in [ElfTarget::RISCV32, ElfTarget::RISCV64] {
        let size_offset = if target.class() == ElfClass::Elf32 {
            40
        } else {
            52
        };
        for (offset, field) in [
            (20, HeaderField::Version),
            (size_offset, HeaderField::HeaderSize),
            (size_offset + 2, HeaderField::ProgramHeaderSize),
        ] {
            let mut bytes = fixture(target, ET_DYN).build();
            bytes[offset] = 0;
            assert_header_error(&bytes, target, LoadErrorKind::BadElf, field);
        }
    }
}

#[test]
fn admission_rejects_mismatched_class_machine_and_type() {
    let bytes = fixture(ElfTarget::RISCV32, ET_DYN).build();
    assert_header_error(
        &bytes,
        ElfTarget::RISCV64,
        LoadErrorKind::Unsupported,
        HeaderField::Class,
    );
    let bytes = fixture(ElfTarget::RISCV64, ET_DYN).build();
    assert_header_error(
        &bytes,
        ElfTarget::AARCH64,
        LoadErrorKind::Unsupported,
        HeaderField::Machine,
    );
    let mut bytes = fixture(ElfTarget::AARCH64, ET_DYN).build();
    bytes[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    assert_header_error(
        &bytes,
        ElfTarget::AARCH64,
        LoadErrorKind::Unsupported,
        HeaderField::Machine,
    );
    let bytes = fixture(ElfTarget::RISCV64, ET_REL).build();
    assert_header_error(
        &bytes,
        ElfTarget::RISCV64,
        LoadErrorKind::Unsupported,
        HeaderField::Type,
    );
}

#[test]
fn admission_checks_the_register_model_and_leaves_calling_conventions_to_the_runtime() {
    for target in [ElfTarget::RISCV32, ElfTarget::RISCV64] {
        for flags in [8, 9] {
            let bytes = fixture(target, ET_DYN).with_flags(flags).build();
            assert_header_error(
                &bytes,
                target,
                LoadErrorKind::Unsupported,
                HeaderField::Flags,
            );
        }
        for flags in [0, 1, 2, 4, 6, 0x10, 0x11] {
            let bytes = fixture(target, ET_DYN).with_flags(flags).build();
            assert_eq!(
                loader(&bytes, target).admit().unwrap().header().flags(),
                flags
            );
        }
    }
    let bytes = fixture(ElfTarget::AARCH64, ET_DYN).with_flags(1).build();
    loader(&bytes, ElfTarget::AARCH64)
        .admit()
        .unwrap()
        .inspect()
        .unwrap();
}

/// Change numeric fields of this one-program-header fixture to big endian.
fn big_endian(mut bytes: Vec<u8>) -> Vec<u8> {
    bytes[EI_DATA] = ELFDATA2MSB;
    let is32 = bytes[EI_CLASS] == 1;
    let fields: &[(usize, usize)] = if is32 {
        &[
            (16, 2),
            (18, 2),
            (20, 4),
            (24, 4),
            (28, 4),
            (32, 4),
            (36, 4),
            (40, 2),
            (42, 2),
            (44, 2),
            (46, 2),
            (48, 2),
            (50, 2),
        ]
    } else {
        &[
            (16, 2),
            (18, 2),
            (20, 4),
            (24, 8),
            (32, 8),
            (40, 8),
            (48, 4),
            (52, 2),
            (54, 2),
            (56, 2),
            (58, 2),
            (60, 2),
            (62, 2),
        ]
    };
    for &(offset, size) in fields {
        bytes[offset..offset + size].reverse();
    }
    if is32 {
        for field in bytes[52..].chunks_exact_mut(4) {
            field.reverse();
        }
    } else {
        bytes[64..68].reverse();
        bytes[68..72].reverse();
        for field in bytes[72..].chunks_exact_mut(8) {
            field.reverse();
        }
    }
    bytes
}

#[test]
fn endian_decoding_is_independent_of_the_native_targets() {
    for native in [ElfTarget::RISCV32, ElfTarget::RISCV64] {
        let bytes = big_endian(
            fixture(native, ET_DYN)
                .with_entry(0x1234_5678)
                .with_program_header(ProgramHeaderFixture::load())
                .build(),
        );
        assert_header_error(
            &bytes,
            native,
            LoadErrorKind::Unsupported,
            HeaderField::Endian,
        );
        let target = native.with_endian(ElfData::Big);
        let image = loader(&bytes, target).admit().unwrap().inspect().unwrap();
        assert_eq!(image.header().entry(), 0x1234_5678);
        assert_eq!(image.program_headers()[0].vaddr().get(), 0x1000);
        assert_eq!(image.program_headers()[0].file_size(), 4);
        assert_eq!(image.program_headers()[0].flags(), PF_R | PF_X);
    }
}

struct ProbeReader<'a> {
    bytes: &'a [u8],
    file_len: u64,
    reads: &'a Cell<usize>,
    fail_at: Option<usize>,
}

impl ElfReader for ProbeReader<'_> {
    fn len(&self) -> LoadResult<u64> {
        if self.fail_at == Some(0) {
            return Err(LoadError::new(LoadErrorKind::Io, ErrorContext::None));
        }
        Ok(self.file_len)
    }

    fn read_exact_at(&self, offset: u64, dst: &mut [u8]) -> LoadResult<()> {
        let call = self.reads.get() + 1;
        self.reads.set(call);
        if self.fail_at == Some(call) {
            return Err(LoadError::new(
                LoadErrorKind::Io,
                ErrorContext::FileRange {
                    offset,
                    len: dst.len() as u64,
                    file_len: self.file_len,
                },
            ));
        }
        SliceElfReader::new(self.bytes).read_exact_at(offset, dst)
    }
}

#[test]
fn default_limits_do_not_charge_unmapped_file_contents() {
    let target = ElfTarget::RISCV64;
    let bytes = fixture(target, ET_DYN)
        .with_program_header(ProgramHeaderFixture::load())
        .build();
    let reads = Cell::new(0);
    let reader = ProbeReader {
        bytes: &bytes,
        file_len: 128 * 1024 * 1024,
        reads: &reads,
        fail_at: None,
    };
    ImageLoader::new(reader, LoadRequest::new(target, LoadLimits::DEFAULT))
        .admit()
        .unwrap()
        .inspect()
        .unwrap();
    assert_eq!(reads.get(), 3);
}

#[test]
fn file_and_header_count_limits_precede_further_reads() {
    let target = ElfTarget::RISCV64;
    let bytes = fixture(target, ET_DYN)
        .with_program_header(ProgramHeaderFixture::load())
        .build();
    for (limits, expected_reads, resource) in [
        (
            LoadLimits::DEFAULT.with_max_file_len(0),
            0,
            LimitKind::FileLength,
        ),
        (
            LoadLimits::DEFAULT
                .with_max_file_len(1024)
                .with_max_program_headers(0),
            2,
            LimitKind::ProgramHeaderCount,
        ),
    ] {
        let reads = Cell::new(0);
        let reader = ProbeReader {
            bytes: &bytes,
            file_len: bytes.len() as u64,
            reads: &reads,
            fail_at: None,
        };
        let error = failure(ImageLoader::new(reader, LoadRequest::new(target, limits)).admit());
        assert_error(&error, LoadStage::Admit, LoadErrorKind::ResourceLimit);
        assert_eq!(reads.get(), expected_reads);
        assert!(matches!(
            (error.context(), resource),
            (
                ErrorContext::Limit {
                    resource: LimitKind::FileLength,
                    actual: 120,
                    maximum: 0
                },
                LimitKind::FileLength
            ) | (
                ErrorContext::Limit {
                    resource: LimitKind::ProgramHeaderCount,
                    actual: 1,
                    maximum: 0
                },
                LimitKind::ProgramHeaderCount
            )
        ));
    }
    let exact_limits = LoadLimits::DEFAULT
        .with_max_file_len(bytes.len() as u64)
        .with_max_program_headers(1);
    ImageLoader::new(
        SliceElfReader::new(&bytes),
        LoadRequest::new(target, exact_limits),
    )
    .admit()
    .unwrap()
    .inspect()
    .unwrap();
}

#[test]
fn admission_rejects_overlapping_truncated_and_overflowing_header_tables() {
    let target = ElfTarget::RISCV64;
    for (offset, file_len, kind) in [
        (63, 120, LoadErrorKind::BadElf),
        (100, 120, LoadErrorKind::OutOfBounds),
        (u64::MAX - 4, u64::MAX, LoadErrorKind::IntegerOverflow),
    ] {
        let mut bytes = fixture(target, ET_DYN)
            .with_program_header(ProgramHeaderFixture::load())
            .build();
        bytes[32..40].copy_from_slice(&offset.to_le_bytes());
        let reads = Cell::new(0);
        let reader = ProbeReader {
            bytes: &bytes,
            file_len,
            reads: &reads,
            fail_at: None,
        };
        let error = failure(
            ImageLoader::new(
                reader,
                LoadRequest::new(target, LoadLimits::DEFAULT.with_max_file_len(u64::MAX)),
            )
            .admit(),
        );
        assert_error(&error, LoadStage::Admit, kind);
        assert_eq!(reads.get(), 2); // No program header is read after an invalid table extent.
    }
    let mut bytes = fixture(ElfTarget::RISCV32, ET_DYN)
        .with_program_header(ProgramHeaderFixture::load())
        .build();
    bytes.pop();
    let error = failure(loader(&bytes, ElfTarget::RISCV32).admit());
    assert_error(&error, LoadStage::Admit, LoadErrorKind::OutOfBounds);
}

#[test]
fn reader_failures_keep_their_context_and_acquire_the_correct_stage() {
    let target = ElfTarget::RISCV64;
    let bytes = fixture(target, ET_DYN)
        .with_program_header(ProgramHeaderFixture::load())
        .build();
    for call in 0..=3 {
        let reads = Cell::new(0);
        let reader = ProbeReader {
            bytes: &bytes,
            file_len: bytes.len() as u64,
            reads: &reads,
            fail_at: Some(call),
        };
        let error = failure(
            ImageLoader::new(reader, LoadRequest::new(target, LoadLimits::DEFAULT))
                .admit()
                .and_then(|image| image.inspect()),
        );
        assert_error(
            &error,
            if call == 3 {
                LoadStage::Inspect
            } else {
                LoadStage::Admit
            },
            LoadErrorKind::Io,
        );
        if call != 0 {
            let expected_offset = [0, 0, ELF_IDENT_SIZE as u64, 64][call];
            assert!(
                matches!(error.context(), ErrorContext::FileRange { offset, file_len: 120, .. } if *offset == expected_offset)
            );
        }
        assert_eq!(reads.get(), call);
    }
}

#[test]
fn inspection_reads_only_headers_without_following_sections_or_payload() {
    for target in TARGETS {
        let mut bytes = fixture(target, ET_DYN)
            .with_program_header(ProgramHeaderFixture::load())
            .build();
        // Section metadata is deliberately inaccessible; loading uses segments.
        if target.class() == ElfClass::Elf32 {
            bytes[32..36].copy_from_slice(&u32::MAX.to_le_bytes());
            bytes[48..50].copy_from_slice(&1u16.to_le_bytes());
        } else {
            bytes[40..48].copy_from_slice(&u64::MAX.to_le_bytes());
            bytes[60..62].copy_from_slice(&1u16.to_le_bytes());
        }
        let reads = Cell::new(0);
        let reader = ProbeReader {
            bytes: &bytes,
            file_len: bytes.len() as u64,
            reads: &reads,
            fail_at: Some(4),
        };
        let image = ImageLoader::new(reader, LoadRequest::new(target, LoadLimits::DEFAULT))
            .admit()
            .unwrap()
            .inspect()
            .unwrap();
        assert_eq!(image.program_headers().len(), 1);
        assert_eq!(reads.get(), 3); // Ident, remaining ELF header, one program header.
    }
}

#[test]
fn inspected_program_headers_match_an_independent_parser() {
    for target in TARGETS {
        let bytes = fixture(target, ET_DYN)
            .with_program_header(ProgramHeaderFixture {
                vaddr: TargetAddress::new(0x8123_4560),
                flags: PF_R | PF_W,
                ..ProgramHeaderFixture::load()
            })
            .with_program_header(ProgramHeaderFixture {
                kind: PT_NOTE,
                ..ProgramHeaderFixture::load()
            })
            .build();
        let image = loader(&bytes, target).admit().unwrap().inspect().unwrap();
        let parsed = Elf::parse(&bytes).unwrap();
        assert_eq!(image.program_headers().len(), parsed.program_headers.len());
        for (actual, expected) in image.program_headers().iter().zip(&parsed.program_headers) {
            assert_eq!(actual.r#type(), expected.p_type);
            assert_eq!(actual.flags(), expected.p_flags);
            assert_eq!(actual.file_offset(), expected.p_offset);
            assert_eq!(actual.vaddr().get(), expected.p_vaddr);
            assert_eq!(actual.file_size(), expected.p_filesz);
            assert_eq!(actual.memory_size(), expected.p_memsz);
            assert_eq!(actual.align(), expected.p_align);
        }
    }
}

#[test]
fn inspection_rejects_load_file_sizes_larger_than_memory_sizes() {
    for target in TARGETS {
        let bytes = fixture(target, ET_DYN)
            .with_program_header(ProgramHeaderFixture {
                filesz: 4,
                memsz: 3,
                ..ProgramHeaderFixture::load()
            })
            .build();
        let error = failure(loader(&bytes, target).admit().unwrap().inspect());
        assert_error(&error, LoadStage::Inspect, LoadErrorKind::BadElf);
        assert!(matches!(
            error.context(),
            ErrorContext::ProgramHeader {
                index: 0,
                field: ProgramHeaderField::FileRange,
                value: 4
            }
        ));
    }
}

#[test]
fn inspection_rejects_segment_file_and_virtual_range_errors() {
    let target = ElfTarget::RISCV64;
    for (offset, vaddr, kind) in [
        (119, 0x1000, LoadErrorKind::OutOfBounds),
        (u64::MAX - 1, 0x1000, LoadErrorKind::IntegerOverflow),
        (0, u64::MAX - 1, LoadErrorKind::IntegerOverflow),
    ] {
        let bytes = fixture(target, ET_DYN)
            .with_program_header(ProgramHeaderFixture {
                offset,
                vaddr: TargetAddress::new(vaddr),
                ..ProgramHeaderFixture::load()
            })
            .build();
        let error = failure(loader(&bytes, target).admit().unwrap().inspect());
        assert_error(&error, LoadStage::Inspect, kind);
        if offset != 0 {
            assert!(
                matches!(error.context(), ErrorContext::FileRange { offset: actual, len: 4, file_len: 120 } if *actual == offset)
            );
        } else {
            assert!(matches!(
                error.context(),
                ErrorContext::ProgramHeader {
                    index: 0,
                    field: ProgramHeaderField::VirtualRange,
                    ..
                }
            ));
        }
    }
}

#[test]
fn inspection_accepts_bss_only_and_file_end_ranges() {
    for target in TARGETS {
        let file_len = if target.class() == ElfClass::Elf32 {
            84
        } else {
            120
        };
        for filesz in [0, 4] {
            let bytes = fixture(target, ET_DYN)
                .with_program_header(ProgramHeaderFixture {
                    offset: file_len - filesz,
                    filesz,
                    ..ProgramHeaderFixture::load()
                })
                .build();
            let image = loader(&bytes, target).admit().unwrap().inspect().unwrap();
            assert_eq!(image.program_headers()[0].file_size(), filesz);
        }
    }
}

#[test]
fn inspection_rejects_duplicate_singleton_headers() {
    const KINDS: [u32; 7] = [
        PT_DYNAMIC,
        PT_LOAD,
        PT_PHDR,
        PT_NOTE,
        PT_GNU_RELRO,
        PT_NULL,
        PT_GNU_STACK,
    ];
    for target in TARGETS {
        for duplicate in [None, Some(PT_PHDR), Some(PT_GNU_STACK)] {
            let mut builder = fixture(target, ET_DYN);
            for kind in KINDS {
                builder = builder.with_program_header(ProgramHeaderFixture {
                    kind,
                    flags: PF_R,
                    ..ProgramHeaderFixture::load()
                });
            }
            if let Some(kind) = duplicate {
                builder = builder.with_program_header(ProgramHeaderFixture {
                    kind,
                    flags: PF_R,
                    ..ProgramHeaderFixture::load()
                });
            }
            let bytes = builder.build();
            let result = loader(&bytes, target).admit().unwrap().inspect();
            if let Some(kind) = duplicate {
                let error = failure(result);
                assert_error(&error, LoadStage::Inspect, LoadErrorKind::BadElf);
                assert!(matches!(
                    error.context(),
                    ErrorContext::ProgramHeader {
                        index: 7,
                        field,
                        value,
                    } if *value == u64::from(kind) && matches!(
                        (kind, field),
                        (PT_PHDR, ProgramHeaderField::DuplicatePhdr)
                            | (PT_GNU_STACK, ProgramHeaderField::DuplicateStack)
                    )
                ));
            } else {
                // Distinct singleton types must not share a seen flag.
                assert_eq!(result.unwrap().program_headers().len(), KINDS.len());
            }
        }
    }
}

#[test]
fn only_local_planning_rejects_duplicate_dynamic_and_relro_headers() {
    for target in TARGETS {
        for kind in [PT_DYNAMIC, PT_GNU_RELRO] {
            let header = ProgramHeaderFixture {
                kind,
                ..ProgramHeaderFixture::load()
            };
            let mut bytes = fixture(target, ET_DYN)
                .with_entry(0x1000)
                .with_program_header(ProgramHeaderFixture {
                    filesz: 0x100,
                    ..ProgramHeaderFixture::load()
                })
                .with_program_header(header)
                .with_program_header(header)
                .build();
            bytes.resize(0x100, 0);
            let inspect = || loader(&bytes, target).admit().unwrap().inspect().unwrap();
            let error = failure(inspect().plan());
            assert_error(&error, LoadStage::Plan, LoadErrorKind::BadElf);
            assert!(matches!(
                error.context(),
                ErrorContext::ProgramHeader { index: 2, field, value }
                    if *value == u64::from(kind) && matches!(
                        (kind, field),
                        (PT_DYNAMIC, ProgramHeaderField::DuplicateDynamic)
                            | (PT_GNU_RELRO, ProgramHeaderField::DuplicateRelro)
                    )
            ));
            assert!(inspect().plan_for_interpreter(16).is_ok());
        }
    }
}

#[test]
fn inspection_accepts_repeated_load_and_note_headers() {
    let target = ElfTarget::RISCV64;
    for kind in [PT_LOAD, PT_NOTE, PT_GNU_EH_FRAME] {
        let header = ProgramHeaderFixture {
            kind,
            ..ProgramHeaderFixture::load()
        };
        let bytes = fixture(target, ET_DYN)
            .with_program_header(header)
            .with_program_header(header)
            .build();
        assert_eq!(
            loader(&bytes, target)
                .admit()
                .unwrap()
                .inspect()
                .unwrap()
                .program_headers()
                .len(),
            2
        );
    }
}

#[test]
fn inspection_preserves_runtime_and_unknown_program_headers() {
    for target in TARGETS {
        for kind in [PT_INTERP, PT_TLS, PT_SHLIB, 0x1234_5678, 0x7000_0003] {
            let bytes = fixture(target, ET_DYN)
                .with_program_header(ProgramHeaderFixture {
                    kind,
                    ..ProgramHeaderFixture::load()
                })
                .build();
            let image = loader(&bytes, target).admit().unwrap().inspect().unwrap();
            assert_eq!(image.program_headers()[0].r#type(), kind);
        }
    }
}

#[test]
fn inspection_checks_stack_execution_policy() {
    for target in TARGETS {
        for flags in [PF_R | PF_W, PF_R | PF_W | PF_X] {
            let bytes = fixture(target, ET_DYN)
                .with_program_header(ProgramHeaderFixture {
                    kind: PT_GNU_STACK,
                    flags,
                    ..ProgramHeaderFixture::load()
                })
                .build();
            let result = loader(&bytes, target).admit().unwrap().inspect();
            if flags & PF_X == 0 {
                assert!(result.is_ok());
            } else {
                let error = failure(result);
                assert_error(
                    &error,
                    LoadStage::Inspect,
                    LoadErrorKind::PermissionConflict,
                );
                assert!(matches!(
                    error.context(),
                    ErrorContext::ProgramHeader {
                        field: ProgramHeaderField::ExecutableStack,
                        ..
                    }
                ));
            }
        }
    }
}

#[test]
fn inspection_checks_ranges_only_for_consumed_program_headers() {
    for target in TARGETS {
        for (kind, offset, filesz, memsz, expected) in [
            (PT_LOAD, 0, 2, 1, LoadErrorKind::BadElf),
            (PT_INTERP, 0x1000, 4, 4, LoadErrorKind::OutOfBounds),
        ] {
            let bytes = fixture(target, ET_DYN)
                .with_program_header(ProgramHeaderFixture {
                    kind,
                    offset,
                    filesz,
                    memsz,
                    ..ProgramHeaderFixture::load()
                })
                .build();
            let error = failure(loader(&bytes, target).admit().unwrap().inspect());
            assert_error(&error, LoadStage::Inspect, expected);
        }
        let stack = ProgramHeaderFixture {
            kind: PT_GNU_STACK,
            flags: PF_R | PF_W,
            ..ProgramHeaderFixture::load()
        };
        let bytes = fixture(target, ET_DYN)
            .with_program_header(stack)
            .with_program_header(stack)
            .build();
        let error = failure(loader(&bytes, target).admit().unwrap().inspect());
        assert_error(&error, LoadStage::Inspect, LoadErrorKind::BadElf);
        assert!(matches!(
            error.context(),
            ErrorContext::ProgramHeader {
                index: 1,
                field: ProgramHeaderField::DuplicateStack,
                ..
            }
        ));
    }
}

#[test]
fn inspection_uses_only_the_interpreter_file_range() {
    let target = ElfTarget::RISCV64;
    let bytes = fixture(target, ET_DYN)
        .with_program_header(ProgramHeaderFixture {
            kind: PT_INTERP,
            vaddr: TargetAddress::new(u64::MAX),
            memsz: 1,
            ..ProgramHeaderFixture::load()
        })
        .build();
    assert!(loader(&bytes, target).admit().unwrap().inspect().is_ok());
}

#[test]
fn inspection_ignores_opaque_header_fields() {
    let target = ElfTarget::RISCV64;
    for kind in [PT_NULL, PT_TLS, PT_DYNAMIC, PT_GNU_RELRO, 0x1234_5678] {
        let bytes = fixture(target, ET_DYN)
            .with_program_header(ProgramHeaderFixture {
                kind,
                offset: u64::MAX,
                vaddr: TargetAddress::new(u64::MAX),
                filesz: u64::MAX,
                memsz: u64::MAX,
                ..ProgramHeaderFixture::load()
            })
            .build();
        assert_eq!(
            loader(&bytes, target)
                .admit()
                .unwrap()
                .inspect()
                .unwrap()
                .program_headers()[0]
                .r#type(),
            kind
        );
    }
}
