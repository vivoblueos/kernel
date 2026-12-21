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

//! Dynamic admission, bounded table scanning and relocation wire decoding.

// Relocation tests reuse the same dynamic ELF fixture and observed mapping.
#[path = "lifecycle.rs"]
mod lifecycle;
#[path = "load.rs"]
mod load;
#[path = "relocation.rs"]
mod relocation;
#[path = "seal.rs"]
mod seal;

use super::{
    fixture::{ElfFixtureBuilder, ProgramHeaderFixture},
    TARGETS,
};
use crate::{
    elf::RelocationAddend,
    error::{ErrorContext, LimitKind, LoadErrorKind, LoadStage},
    image::{DecodedImage, ImageLoader, PlannedImage},
    memory::{
        AllocationOffset, ImageLayout, MemoryPermissions, Placement, ProtectionLevel, TargetAddress,
    },
    ElfClass, ElfData, ElfReader, ElfTarget, ImageAllocator, ImageMapping, LoadError, LoadLimits,
    LoadPurpose, LoadRequest, LoadResult,
};
use alloc::{rc::Rc, vec, vec::Vec};
use blueos_test_macro::test;
use core::{
    cell::{Cell, RefCell},
    ops::Range,
};
use goblin::elf::{
    dynamic::{
        DF_1_NOW, DF_1_PIE, DF_BIND_NOW, DF_TEXTREL, DT_BIND_NOW, DT_DEBUG, DT_FLAGS, DT_FLAGS_1,
        DT_GNU_HASH, DT_HASH, DT_INIT, DT_JMPREL, DT_NEEDED, DT_NULL, DT_PLTREL, DT_PLTRELSZ,
        DT_REL, DT_RELA, DT_RELAENT, DT_RELASZ, DT_RELENT, DT_RELSZ, DT_RPATH, DT_SONAME, DT_STRSZ,
        DT_STRTAB, DT_SYMENT, DT_SYMTAB, DT_VERNEED, DT_VERNEEDNUM,
    },
    header::{EI_DATA, EM_AARCH64, EM_RISCV, ET_DYN, ET_EXEC},
    program_header::{PF_R, PF_W, PF_X, PT_DYNAMIC, PT_LOAD},
};

const BASE: u64 = 0x1000;
const DATA: usize = 0x300;
const DYNVA: u64 = 0x2000;
const RELVA: u64 = 0x2400;
const STRVA: u64 = 0x2500;
const TARGET: u64 = 0x2800;
const STRINGS: &[u8] = b"\0liba.so\0libb.so\0";

struct Fixture {
    bytes: Vec<u8>,
    target: ElfTarget,
    file_len: u64,
}

impl Fixture {
    fn new(target: ElfTarget, tags: &[(u64, u64)]) -> Self {
        let class = target.class();
        let size = match class {
            ElfClass::Elf32 => 8,
            ElfClass::Elf64 => 16,
        };
        let builder = match class {
            ElfClass::Elf32 => ElfFixtureBuilder::elf32(EM_RISCV, ET_DYN),
            ElfClass::Elf64 => ElfFixtureBuilder::elf64(
                if target.machine() == ElfTarget::AARCH64.machine() {
                    EM_AARCH64
                } else {
                    EM_RISCV
                },
                ET_DYN,
            ),
        };
        let mut bytes = builder
            .with_entry(BASE)
            .with_program_header(ProgramHeaderFixture {
                kind: PT_LOAD,
                flags: PF_R | PF_X,
                offset: 0x200,
                vaddr: TargetAddress::new(BASE),
                filesz: 0x100,
                memsz: 0x100,
                align: 16,
            })
            .with_program_header(ProgramHeaderFixture {
                kind: PT_LOAD,
                flags: PF_R | PF_W,
                offset: DATA as u64,
                vaddr: TargetAddress::new(DYNVA),
                filesz: 0x900,
                memsz: 0x900,
                align: 16,
            })
            .with_program_header(ProgramHeaderFixture {
                kind: PT_DYNAMIC,
                flags: PF_R | PF_W,
                offset: DATA as u64,
                vaddr: TargetAddress::new(DYNVA),
                filesz: (tags.len() * size) as u64,
                memsz: (tags.len() * size) as u64,
                align: 4,
            })
            .build();
        if target.endian() == ElfData::Big {
            let header_fields: &[(usize, usize)] = match class {
                ElfClass::Elf32 => &[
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
                ],
                ElfClass::Elf64 => &[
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
                ],
            };
            for &(offset, len) in header_fields {
                bytes[offset..offset + len].reverse();
            }
            let (start, stride, fields): (usize, usize, &[(usize, usize)]) = match class {
                ElfClass::Elf32 => (
                    52,
                    32,
                    &[
                        (0, 4),
                        (4, 4),
                        (8, 4),
                        (12, 4),
                        (16, 4),
                        (20, 4),
                        (24, 4),
                        (28, 4),
                    ],
                ),
                ElfClass::Elf64 => (
                    64,
                    56,
                    &[
                        (0, 4),
                        (4, 4),
                        (8, 8),
                        (16, 8),
                        (24, 8),
                        (32, 8),
                        (40, 8),
                        (48, 8),
                    ],
                ),
            };
            for index in 0..3 {
                for &(offset, len) in fields {
                    let offset = start + index * stride + offset;
                    bytes[offset..offset + len].reverse();
                }
            }
            bytes[EI_DATA] = 2;
        }
        bytes.resize(0xc00, 0xa5);
        let mut fixture = Self {
            file_len: bytes.len() as u64,
            bytes,
            target,
        };
        for (index, &(tag, value)) in tags.iter().enumerate() {
            fixture.word(DATA + index * size, tag);
            fixture.word(DATA + index * size + size / 2, value);
        }
        let strings = fixture.file_offset(STRVA);
        fixture.bytes[strings..strings + STRINGS.len()].copy_from_slice(STRINGS);
        fixture
    }

    fn word(&mut self, offset: usize, value: u64) {
        let len = match self.target.class() {
            ElfClass::Elf32 => 4,
            ElfClass::Elf64 => 8,
        };
        self.number(offset, value, len);
    }

    fn number(&mut self, offset: usize, value: u64, len: usize) {
        let bytes = match self.target.endian() {
            ElfData::Little => value.to_le_bytes(),
            ElfData::Big => value.to_be_bytes(),
        };
        let source = if self.target.endian() == ElfData::Little {
            &bytes[..len]
        } else {
            &bytes[8 - len..]
        };
        self.bytes[offset..offset + len].copy_from_slice(source);
    }

    fn add_metadata_header(&mut self, kind: u32) {
        let (base, stride, count) = match self.target.class() {
            ElfClass::Elf32 => (52, 32, 44),
            ElfClass::Elf64 => (64, 56, 56),
        };
        self.bytes[base + 3 * stride..base + 4 * stride].fill(0);
        self.number(count, 4, 2);
        self.ph(3, 0, u64::from(kind));
    }

    fn ph(&mut self, index: usize, field: usize, value: u64) {
        // Field numbers follow kind/offset/vaddr/filesz/memsz for both classes.
        let (base, stride, offset, len) = match self.target.class() {
            ElfClass::Elf32 => (52, 32, [0, 4, 8, 16, 20][field], 4),
            ElfClass::Elf64 => (
                64,
                56,
                [0, 8, 16, 32, 40][field],
                if field == 0 { 4 } else { 8 },
            ),
        };
        self.number(base + index * stride + offset, value, len);
    }

    fn entry(&mut self, value: u64) {
        self.word(24, value);
    }
    fn file_offset(&self, vaddr: u64) -> usize {
        DATA + (vaddr - DYNVA) as usize
    }

    fn relocation(
        &mut self,
        address: u64,
        kind: u64,
        offset: u64,
        symbol: u32,
        raw_type: u32,
        addend: i64,
    ) {
        let file = self.file_offset(address);
        self.word(file, offset);
        let width = match self.target.class() {
            ElfClass::Elf32 => 4,
            ElfClass::Elf64 => 8,
        };
        let info = match self.target.class() {
            ElfClass::Elf32 => (u64::from(symbol) << 8) | u64::from(raw_type),
            ElfClass::Elf64 => (u64::from(symbol) << 32) | u64::from(raw_type),
        };
        self.word(file + width, info);
        if kind == DT_RELA {
            self.word(file + 2 * width, addend as u64);
        }
    }
}

#[derive(Default)]
struct State {
    dynamic_reads: Cell<usize>,
    reader_drops: Cell<usize>,
    prepares: Cell<usize>,
    reads: Cell<usize>,
    writes: Cell<usize>,
    drops: Cell<usize>,
    live: Cell<usize>,
    fail_read: Cell<Option<usize>>,
    fail_write: Cell<Option<usize>>,
    protection_level: Cell<ProtectionLevel>,
    protects: Cell<usize>,
    protection: RefCell<Vec<(AllocationOffset, u64, MemoryPermissions)>>,
    fail_protect: Cell<Option<usize>>,
}

#[must_use = "the input retains its read observer"]
struct Input<'a> {
    fixture: &'a Fixture,
    state: Rc<State>,
}
impl ElfReader for Input<'_> {
    fn len(&self) -> LoadResult<u64> {
        Ok(self.fixture.file_len)
    }
    fn read_exact_at(&self, offset: u64, dst: &mut [u8]) -> LoadResult<()> {
        if offset >= DATA as u64 {
            self.state
                .dynamic_reads
                .set(self.state.dynamic_reads.get() + 1);
        }
        let end = offset
            .checked_add(dst.len() as u64)
            .filter(|end| *end <= self.fixture.file_len)
            .ok_or_else(|| {
                LoadError::new(
                    LoadErrorKind::Io,
                    ErrorContext::FileRange {
                        offset,
                        len: dst.len() as u64,
                        file_len: self.fixture.file_len,
                    },
                )
            })?;
        dst.fill(0);
        if offset < self.fixture.bytes.len() as u64 {
            let end = end.min(self.fixture.bytes.len() as u64) as usize;
            let len = end - offset as usize;
            dst[..len].copy_from_slice(&self.fixture.bytes[offset as usize..end]);
        }
        Ok(())
    }
}
impl Drop for Input<'_> {
    fn drop(&mut self) {
        self.state
            .reader_drops
            .set(self.state.reader_drops.get() + 1);
    }
}

struct Allocator {
    state: Rc<State>,
    base: u64,
}
#[must_use = "keep test backing alive until the image is discarded"]
struct Allocation {
    state: Rc<State>,
    bytes: Vec<u8>,
    base: TargetAddress,
    align: u64,
}
impl Drop for Allocation {
    fn drop(&mut self) {
        self.state.live.set(self.state.live.get() - 1);
        self.state.drops.set(self.state.drops.get() + 1);
    }
}
impl ImageAllocator for Allocator {
    type Allocation = Allocation;
    fn prepare_image(&mut self, layout: &ImageLayout) -> LoadResult<Self::Allocation> {
        self.state.prepares.set(self.state.prepares.get() + 1);
        self.state.live.set(self.state.live.get() + 1);
        Ok(Allocation {
            state: self.state.clone(),
            bytes: vec![0; layout.size() as usize],
            base: match layout.placement() {
                Placement::Anywhere => TargetAddress::new(self.base),
                Placement::Fixed(range) => range.start(),
            },
            align: layout.align(),
        })
    }
}
impl Allocation {
    fn range(&self, offset: AllocationOffset, len: usize) -> LoadResult<Range<usize>> {
        let end = offset
            .value()
            .checked_add(len as u64)
            .filter(|end| *end <= self.bytes.len() as u64)
            .ok_or_else(|| LoadError::new(LoadErrorKind::OutOfBounds, ErrorContext::None))?;
        Ok(offset.value() as usize..end as usize)
    }
}
impl ImageMapping for Allocation {
    fn protection_level(&self) -> ProtectionLevel {
        self.state.protection_level.get()
    }

    fn set_permissions(
        &mut self,
        offset: AllocationOffset,
        len: u64,
        permissions: MemoryPermissions,
    ) -> LoadResult<()> {
        self.state.protects.set(self.state.protects.get() + 1);
        self.state
            .protection
            .borrow_mut()
            .push((offset, len, permissions));
        if self.state.fail_protect.get() == Some(self.state.protects.get()) {
            return Err(LoadError::new(LoadErrorKind::Backend, ErrorContext::None));
        }
        Ok(())
    }

    fn base(&self) -> TargetAddress {
        self.base
    }
    fn len(&self) -> u64 {
        self.bytes.len() as u64
    }
    fn align(&self) -> u64 {
        self.align
    }
    fn read(&self, offset: AllocationOffset, dst: &mut [u8]) -> LoadResult<()> {
        self.state.reads.set(self.state.reads.get() + 1);
        if self.state.fail_read.get() == Some(self.state.reads.get()) {
            dst.fill(0xff);
            return Err(LoadError::new(
                LoadErrorKind::Io,
                ErrorContext::DynamicTag {
                    tag: DT_REL,
                    value: offset.value(),
                },
            ));
        }
        dst.copy_from_slice(&self.bytes[self.range(offset, dst.len())?]);
        Ok(())
    }
    fn write(&mut self, offset: AllocationOffset, src: &[u8]) -> LoadResult<()> {
        let range = self.range(offset, src.len())?;
        self.bytes[range].copy_from_slice(src);
        self.state.writes.set(self.state.writes.get() + 1);
        if self.state.fail_write.get() == Some(self.state.writes.get()) {
            return Err(LoadError::new(LoadErrorKind::Io, ErrorContext::None));
        }
        Ok(())
    }
    fn zero(&mut self, offset: AllocationOffset, len: u64) -> LoadResult<()> {
        let len = usize::try_from(len)
            .map_err(|_| LoadError::new(LoadErrorKind::OutOfBounds, ErrorContext::None))?;
        let range = self.range(offset, len)?;
        self.bytes[range].fill(0);
        Ok(())
    }
}

fn request(target: ElfTarget, purpose: LoadPurpose, limits: LoadLimits) -> LoadRequest {
    LoadRequest::new(target, limits).with_purpose(purpose)
}
fn plan<'a>(
    fixture: &'a Fixture,
    purpose: LoadPurpose,
    limits: LoadLimits,
    state: Rc<State>,
) -> LoadResult<PlannedImage<Input<'a>>> {
    plan_with_request(fixture, request(fixture.target, purpose, limits), state)
}

fn plan_with_request(
    fixture: &Fixture,
    request: LoadRequest,
    state: Rc<State>,
) -> LoadResult<PlannedImage<Input<'_>>> {
    ImageLoader::new(Input { fixture, state }, request)
        .admit()?
        .inspect()?
        .plan()
}
fn load(
    fixture: &Fixture,
    purpose: LoadPurpose,
    limits: LoadLimits,
    state: Rc<State>,
) -> LoadResult<DecodedImage<Allocation>> {
    plan(fixture, purpose, limits, state.clone())?
        .allocate(Allocator {
            state,
            base: 0x8000,
        })?
        .map()?
        .decode()
}
fn failure<T>(result: LoadResult<T>) -> LoadError {
    match result {
        Err(error) => error,
        Ok(_) => panic!("invalid dynamic image accepted"),
    }
}
fn relocation_size(class: ElfClass, kind: u64) -> u64 {
    match (class, kind) {
        (ElfClass::Elf32, DT_REL) => 8,
        (ElfClass::Elf32, _) => 12,
        (ElfClass::Elf64, DT_REL) => 16,
        (ElfClass::Elf64, _) => 24,
    }
}
fn tags(class: ElfClass, kind: u64, address: u64, count: u64) -> Vec<(u64, u64)> {
    let size = relocation_size(class, kind);
    let (length, entry) = if kind == DT_REL {
        (DT_RELSZ, DT_RELENT)
    } else {
        (DT_RELASZ, DT_RELAENT)
    };
    vec![(kind, address), (length, count * size), (entry, size)]
}

#[test]
fn dynamic_decodes_rel_and_rela_for_both_classes_and_byte_orders() {
    for base in TARGETS {
        for endian in [ElfData::Little, ElfData::Big] {
            let target = base.with_endian(endian);
            for kind in [DT_REL, DT_RELA] {
                let mut dynamic = tags(target.class(), kind, RELVA, 2);
                dynamic.push((DT_NULL, 0));
                let mut fixture = Fixture::new(target, &dynamic);
                let size = relocation_size(target.class(), kind);
                let raw_type = if target.class() == ElfClass::Elf32 {
                    3
                } else {
                    0x12345678
                };
                let minimum_addend = if target.class() == ElfClass::Elf32 {
                    i64::from(i32::MIN)
                } else {
                    i64::MIN
                };
                fixture.relocation(RELVA, kind, TARGET, 7, raw_type, -17);
                fixture.relocation(RELVA + size, kind, TARGET + 8, 0, 2, minimum_addend);
                let state = Rc::new(State::default());
                let image = load(
                    &fixture,
                    LoadPurpose::Executable,
                    LoadLimits::DEFAULT,
                    state.clone(),
                )
                .unwrap();
                assert_eq!(image.entry().unwrap().get(), 0x8000);
                assert_eq!(state.reader_drops.get(), 1);
                assert_eq!(image.relocations().len(), 2);
                assert_eq!(image.relocations()[0].offset.get(), TARGET);
                assert_eq!(image.relocations()[0].symbol_index, 7);
                assert_eq!(image.relocations()[0].raw_type, raw_type);
                assert_eq!(
                    image.relocations()[0].addend,
                    if kind == DT_REL {
                        RelocationAddend::Implicit
                    } else {
                        RelocationAddend::Explicit(-17)
                    }
                );
                assert_eq!(
                    image.relocations()[1].addend,
                    if kind == DT_REL {
                        RelocationAddend::Implicit
                    } else {
                        RelocationAddend::Explicit(minimum_addend)
                    }
                );
                let mut untouched = [0; 8];
                image
                    .allocation()
                    .read(AllocationOffset::new(TARGET - BASE), &mut untouched)
                    .unwrap();
                assert_eq!(untouched, [0xa5; 8]); // Decoding does not apply relocation writes.
                assert_eq!(state.live.get(), 1);
                assert_eq!(state.drops.get(), 0);
                drop(image);
                assert_eq!(state.drops.get(), 1);
                assert_eq!(state.live.get(), 0);
            }
        }
    }
}

#[test]
fn shared_objects_accept_no_entry_and_no_soname_but_require_dynamic() {
    for target in TARGETS {
        let mut fixture = Fixture::new(target, &[(DT_NULL, 0)]);
        fixture.entry(0);
        let state = Rc::new(State::default());
        let image = load(
            &fixture,
            LoadPurpose::SharedObject,
            LoadLimits::DEFAULT,
            state.clone(),
        )
        .unwrap();
        assert_eq!(image.entry(), None);
        assert!(image.dynamic().unwrap().value(DT_SONAME).is_none());
        drop(image);
        assert_eq!(
            failure(plan(
                &fixture,
                LoadPurpose::Executable,
                LoadLimits::DEFAULT,
                state.clone()
            ))
            .kind(),
            LoadErrorKind::BadElf
        );
        fixture.ph(2, 0, 0);
        assert_eq!(
            failure(plan(
                &fixture,
                LoadPurpose::SharedObject,
                LoadLimits::DEFAULT,
                state
            ))
            .kind(),
            LoadErrorKind::BadElf
        );
    }
}

#[test]
fn shared_objects_reject_exec_pie_and_invalid_nonzero_entries() {
    for target in TARGETS {
        for case in 0..3 {
            let mut fixture = Fixture::new(
                target,
                &[
                    (DT_FLAGS_1, if case == 1 { DF_1_PIE } else { 0 }),
                    (DT_NULL, 0),
                ],
            );
            if case == 0 {
                fixture.number(16, ET_EXEC as u64, 2);
            }
            if case == 2 {
                fixture.entry(BASE + 1);
            }
            let state = Rc::new(State::default());
            let error = failure(plan(
                &fixture,
                LoadPurpose::SharedObject,
                LoadLimits::DEFAULT,
                state.clone(),
            ));
            assert_eq!(error.stage(), Some(LoadStage::Plan));
            assert_eq!(
                error.kind(),
                if case == 2 {
                    LoadErrorKind::InvalidAlignment
                } else {
                    LoadErrorKind::Unsupported
                }
            );
            if case == 1 {
                assert!(matches!(
                    error.context(),
                    ErrorContext::DynamicTag { tag: DT_FLAGS_1, value }
                        if *value == DF_1_PIE
                ));
            }
            assert_eq!(state.prepares.get(), 0);
        }
    }
}

#[test]
fn runtime_zero_entry_remains_distinct_from_a_missing_dso_entry() {
    let fixture = Fixture::new(ElfTarget::RISCV32, &[(DT_NULL, 0)]);
    let state = Rc::new(State::default());
    let image = plan(
        &fixture,
        LoadPurpose::Executable,
        LoadLimits::DEFAULT,
        state.clone(),
    )
    .unwrap()
    .allocate(Allocator { state, base: 0 })
    .unwrap()
    .map()
    .unwrap()
    .decode()
    .unwrap();
    assert_eq!(image.entry(), Some(TargetAddress::new(0)));
}

#[test]
fn dynamic_preserves_needed_order_and_unresolved_metadata() {
    let fixture = Fixture::new(
        ElfTarget::RISCV32,
        &[
            (DT_NEEDED, 9),
            (DT_STRTAB, STRVA),
            (DT_STRSZ, STRINGS.len() as u64),
            (DT_NEEDED, 1),
            (DT_NEEDED, 9),
            (DT_SONAME, 1),
            (DT_INIT, BASE),
            (DT_NULL, 0),
        ],
    );
    let image = load(
        &fixture,
        LoadPurpose::SharedObject,
        LoadLimits::DEFAULT,
        Rc::new(State::default()),
    )
    .unwrap();
    let info = image.dynamic().unwrap();
    assert_eq!(info.needed().collect::<Vec<_>>(), [9, 1, 9]);
    assert_eq!(info.value(DT_SONAME), Some(1));
    assert_eq!(info.value(DT_INIT), Some(BASE));
}

#[test]
fn dynamic_preserves_unconsumed_tags_and_flag_bits() {
    let entries = [
        (DT_RPATH, 1),
        (DT_VERNEED, 0x1234),
        (DT_VERNEEDNUM, 1),
        (0x12345678, 0),
        (0x12345678, 1),
        (DT_FLAGS, DF_TEXTREL),
        (DT_FLAGS_1, 0x80000000),
        (DT_NULL, 0),
    ];
    for target in TARGETS {
        let fixture = Fixture::new(target, &entries);
        let image = plan(
            &fixture,
            LoadPurpose::Executable,
            LoadLimits::DEFAULT,
            Rc::new(State::default()),
        )
        .unwrap();
        let info = image.dynamic().unwrap();
        assert_eq!(info.value(DT_VERNEED), Some(0x1234));
        assert_eq!(info.value(DT_FLAGS_1), Some(0x80000000));
        assert_eq!(info.value(0x12345678), Some(0));
    }
}

#[test]
fn packed_relocations_are_rejected_only_when_decoding_locally() {
    for tag in [
        36,
        0x4000_0026,
        0x6000_000f,
        0x6000_0011,
        0x6fff_e000,
        0x7000_0012,
    ] {
        let fixture = Fixture::new(ElfTarget::AARCH64, &[(tag, RELVA), (DT_NULL, 0)]);
        let state = Rc::new(State::default());
        let error = failure(load(
            &fixture,
            LoadPurpose::Executable,
            LoadLimits::DEFAULT,
            state.clone(),
        ));
        assert_eq!(error.kind(), LoadErrorKind::UnsupportedRelocation);
        assert_eq!(error.stage(), Some(LoadStage::Decode));
        assert!(
            matches!(error.context(), ErrorContext::DynamicTag { tag: actual, value: RELVA } if *actual == tag)
        );
        assert_eq!(state.live.get(), 0);
    }
}

#[test]
fn riscv_skips_aarch64_tags_and_reports_the_first_unsupported_relocation_table() {
    let entries = [
        (0x7000_0012, RELVA),     // DT_AARCH64_AUTH_RELR
        (0x6000_0011, RELVA + 8), // DT_ANDROID_RELA
        (36, RELVA),              // DT_RELR
        (DT_NULL, 0),
    ];
    for target in [ElfTarget::RISCV32, ElfTarget::RISCV64] {
        let fixture = Fixture::new(target, &entries);
        let error = failure(load(
            &fixture,
            LoadPurpose::Executable,
            LoadLimits::DEFAULT,
            Rc::new(State::default()),
        ));
        assert_eq!(error.kind(), LoadErrorKind::UnsupportedRelocation);
        assert!(matches!(
            error.context(),
            ErrorContext::DynamicTag { tag: 0x6000_0011, value } if *value == RELVA + 8
        ));
    }
}

#[test]
fn dynamic_requires_termination_and_complete_entries() {
    for case in 0..3 {
        let mut fixture = Fixture::new(ElfTarget::RISCV32, &[(DT_DEBUG, 0)]);
        if case == 1 {
            fixture.ph(2, 3, 0);
        }
        if case == 2 {
            fixture.ph(2, 3, 7);
        }
        let error = failure(plan(
            &fixture,
            LoadPurpose::Executable,
            LoadLimits::DEFAULT,
            Rc::new(State::default()),
        ));
        assert_eq!(error.kind(), LoadErrorKind::BadElf);
        assert_eq!(error.stage(), Some(LoadStage::Plan));
        match case {
            0 => assert!(matches!(
                error.context(),
                ErrorContext::DynamicTag {
                    tag: DT_NULL,
                    value: 8
                }
            )),
            _ => assert!(matches!(
                error.context(),
                ErrorContext::TargetRange { start, len, .. }
                    if start.get() == DYNVA && *len == if case == 1 { 0 } else { 7 }
            )),
        }
    }
}

#[test]
fn only_shared_objects_require_unique_flags_1() {
    for target in TARGETS {
        for (first, second) in [(0, 0), (DF_1_NOW, DF_1_PIE), (DF_1_PIE, DF_1_NOW)] {
            let entries = [(DT_FLAGS_1, first), (DT_FLAGS_1, second), (DT_NULL, 0)];
            let fixture = Fixture::new(target, &entries);
            let state = Rc::new(State::default());
            let executable = plan(
                &fixture,
                LoadPurpose::Executable,
                LoadLimits::DEFAULT,
                state.clone(),
            )
            .unwrap();
            assert!(executable
                .dynamic()
                .unwrap()
                .entries()
                .eq(entries[..2].iter().copied()));

            let error = failure(plan(
                &fixture,
                LoadPurpose::SharedObject,
                LoadLimits::DEFAULT,
                state.clone(),
            ));
            assert_eq!(error.stage(), Some(LoadStage::Plan));
            assert_eq!(error.kind(), LoadErrorKind::BadElf);
            assert!(matches!(
                error.context(),
                ErrorContext::DynamicTag { tag: DT_FLAGS_1, value } if *value == second
            ));
            assert_eq!(state.prepares.get(), 0);
        }
    }
}

#[test]
fn dynamic_rejects_ambiguous_local_metadata_including_zero_values() {
    use goblin::elf::dynamic::{
        DT_FINI, DT_FINI_ARRAY, DT_FINI_ARRAYSZ, DT_INIT_ARRAY, DT_INIT_ARRAYSZ, DT_PREINIT_ARRAY,
        DT_PREINIT_ARRAYSZ,
    };
    for tag in [
        DT_REL,
        DT_RELSZ,
        DT_RELENT,
        DT_RELA,
        DT_RELASZ,
        DT_RELAENT,
        DT_JMPREL,
        DT_PLTRELSZ,
        DT_PLTREL,
        DT_INIT,
        DT_FINI,
        DT_INIT_ARRAY,
        DT_INIT_ARRAYSZ,
        DT_FINI_ARRAY,
        DT_FINI_ARRAYSZ,
        DT_PREINIT_ARRAY,
        DT_PREINIT_ARRAYSZ,
    ] {
        let fixture = Fixture::new(ElfTarget::RISCV32, &[(tag, 0), (tag, 0), (DT_NULL, 0)]);
        let error = failure(plan(
            &fixture,
            LoadPurpose::Executable,
            LoadLimits::DEFAULT,
            Rc::new(State::default()),
        ));
        assert_eq!(error.kind(), LoadErrorKind::BadElf);
        assert!(matches!(
            error.context(),
            ErrorContext::DynamicTag { tag: actual, value: 0 } if *actual == tag
        ));
    }
}

#[test]
fn dynamic_must_match_a_file_backed_load_segment() {
    for case in 0..4 {
        let mut fixture = Fixture::new(ElfTarget::RISCV32, &[(DT_NULL, 0)]);
        match case {
            0 => fixture.ph(2, 1, DATA as u64 + 8),
            1 => fixture.ph(1, 3, 0),
            2 => fixture.ph(2, 2, 0x1800),
            _ => fixture.ph(2, 4, 7), // p_memsz is smaller than p_filesz.
        }
        let state = Rc::new(State::default());
        let error = failure(load(
            &fixture,
            LoadPurpose::Executable,
            LoadLimits::DEFAULT,
            state.clone(),
        ));
        assert_eq!(error.kind(), LoadErrorKind::BadElf);
        assert_eq!(error.stage(), Some(LoadStage::Plan));
        assert!(matches!(
            error.context(),
            ErrorContext::TargetRange { start, len: 8, .. }
                if start.get() == if case == 2 { 0x1800 } else { DYNVA }
        ));
        assert_eq!(state.prepares.get(), 0);
    }
}

#[test]
fn dynamic_range_errors_identify_the_pointer_tag() {
    let address = 0x1800;
    for target in TARGETS {
        for (tag, mut dynamic) in [
            (DT_REL, tags(target.class(), DT_REL, address, 1)),
            (DT_RELA, tags(target.class(), DT_RELA, address, 1)),
            (
                DT_JMPREL,
                vec![
                    (DT_JMPREL, address),
                    (DT_PLTRELSZ, relocation_size(target.class(), DT_REL)),
                    (DT_PLTREL, DT_REL),
                    (DT_BIND_NOW, 0),
                ],
            ),
            (
                DT_JMPREL,
                vec![
                    (DT_JMPREL, address),
                    (DT_PLTRELSZ, relocation_size(target.class(), DT_RELA)),
                    (DT_PLTREL, DT_RELA),
                    (DT_BIND_NOW, 0),
                ],
            ),
        ] {
            dynamic.push((DT_NULL, 0));
            let fixture = Fixture::new(target, &dynamic);
            let state = Rc::new(State::default());
            let error = failure(load(
                &fixture,
                LoadPurpose::Executable,
                LoadLimits::DEFAULT,
                state.clone(),
            ));
            assert_eq!(error.kind(), LoadErrorKind::BadElf);
            assert_eq!(error.stage(), Some(LoadStage::Plan));
            assert!(matches!(
                error.context(),
                ErrorContext::DynamicTag { tag: actual, value }
                    if *actual == tag && *value == address
            ));
            assert_eq!(state.prepares.get(), 0);
        }
    }
}

#[test]
fn overlapping_relocation_errors_identify_the_declaring_tag() {
    for target in TARGETS {
        let mut dynamic = tags(target.class(), DT_REL, RELVA, 2);
        dynamic.extend(tags(target.class(), DT_RELA, RELVA, 1));
        dynamic.push((DT_NULL, 0));
        let fixture = Fixture::new(target, &dynamic);
        let error = failure(plan(
            &fixture,
            LoadPurpose::Executable,
            LoadLimits::DEFAULT,
            Rc::new(State::default()),
        ));
        assert!(matches!(
            error.context(),
            ErrorContext::DynamicTag {
                tag: DT_RELA,
                value: RELVA
            }
        ));

        // The PLT range overlaps a valid main table but extends past the
        // file-backed segment. Diagnose its original pointer before merging.
        for format in [DT_REL, DT_RELA] {
            let size = relocation_size(target.class(), format);
            let main = DYNVA + 0x900 - 4 * size;
            let plt = main + size;
            let mut dynamic = tags(target.class(), format, main, 2);
            dynamic.extend([
                (DT_JMPREL, plt),
                (DT_PLTRELSZ, 4 * size),
                (DT_PLTREL, format),
                (DT_BIND_NOW, 0),
                (DT_NULL, 0),
            ]);
            let fixture = Fixture::new(target, &dynamic);
            let state = Rc::new(State::default());
            let error = failure(load(
                &fixture,
                LoadPurpose::Executable,
                LoadLimits::DEFAULT,
                state.clone(),
            ));
            assert_eq!(error.kind(), LoadErrorKind::BadElf);
            assert_eq!(error.stage(), Some(LoadStage::Plan));
            assert!(matches!(
                error.context(),
                ErrorContext::DynamicTag { tag: DT_JMPREL, value } if *value == plt
            ));
            assert_eq!(state.prepares.get(), 0);
        }
    }
}

#[test]
fn dynamic_padding_and_post_null_garbage_do_not_drive_reads_or_allocations() {
    let mut fixture = Fixture::new(ElfTarget::RISCV32, &[(DT_NULL, 0), (DT_RPATH, 1)]);
    fixture.file_len = 64 * 1024 * 1024 - 0x1000;
    fixture.ph(1, 3, fixture.file_len - DATA as u64);
    fixture.ph(1, 4, fixture.file_len - DATA as u64);
    fixture.ph(2, 3, fixture.file_len - DATA as u64);
    fixture.ph(2, 4, fixture.file_len - DATA as u64);
    let state = Rc::new(State::default());
    drop(
        plan(
            &fixture,
            LoadPurpose::Executable,
            LoadLimits::DEFAULT.with_max_dynamic_entries(1),
            state.clone(),
        )
        .unwrap(),
    );
    assert_eq!(state.dynamic_reads.get(), 1);
    assert_eq!(state.prepares.get(), 0);
}

#[test]
fn dynamic_reads_are_batched_and_stop_at_the_entry_budget() {
    for target in TARGETS {
        let mut tags = vec![(DT_NEEDED, 1); 16];
        tags.push((DT_NULL, 0));
        let fixture = Fixture::new(target, &tags);
        for maximum in [16, 17] {
            let state = Rc::new(State::default());
            let result = plan(
                &fixture,
                LoadPurpose::Executable,
                LoadLimits::DEFAULT.with_max_dynamic_entries(maximum),
                state.clone(),
            );
            if maximum == 16 {
                assert_eq!(failure(result).kind(), LoadErrorKind::ResourceLimit);
            } else {
                assert_eq!(result.unwrap().dynamic().unwrap().needed().count(), 16);
            }
            let per_block = if target.class() == ElfClass::Elf32 {
                16
            } else {
                8
            };
            assert_eq!(
                state.dynamic_reads.get() as u64,
                maximum.div_ceil(per_block)
            );
        }
    }
}

#[test]
fn dynamic_entry_budget_is_checked_before_the_next_read() {
    for maximum in [0, 1] {
        let fixture = Fixture::new(ElfTarget::RISCV32, &[(DT_DEBUG, 0), (DT_NULL, 0)]);
        let state = Rc::new(State::default());
        let error = failure(plan(
            &fixture,
            LoadPurpose::Executable,
            LoadLimits::DEFAULT.with_max_dynamic_entries(maximum),
            state.clone(),
        ));
        assert!(
            matches!(error.context(),ErrorContext::Limit {resource:LimitKind::DynamicEntryCount,actual,maximum: bound} if *actual==maximum+1 && *bound==maximum)
        );
        assert_eq!(state.dynamic_reads.get(), maximum as usize);
    }
}

#[test]
fn relocation_tables_require_complete_geometry_and_file_backing() {
    let size = 8;
    for dynamic in [
        vec![(DT_REL, RELVA)],
        vec![(DT_RELSZ, size)],
        vec![(DT_REL, RELVA), (DT_RELSZ, size), (DT_RELENT, 0)],
        vec![(DT_REL, RELVA), (DT_RELSZ, 7), (DT_RELENT, size)],
        vec![(DT_REL, 0x1800), (DT_RELSZ, size), (DT_RELENT, size)],
        vec![(DT_REL, 0x28fc), (DT_RELSZ, size), (DT_RELENT, size)],
    ] {
        let mut dynamic = dynamic;
        dynamic.push((DT_NULL, 0));
        let fixture = Fixture::new(ElfTarget::RISCV32, &dynamic);
        let state = Rc::new(State::default());
        assert_eq!(
            failure(load(
                &fixture,
                LoadPurpose::Executable,
                LoadLimits::DEFAULT,
                state.clone()
            ))
            .kind(),
            LoadErrorKind::BadElf
        );
        assert_eq!(state.prepares.get(), 0);
    }
}

#[test]
fn relocation_budget_counts_all_tables_before_allocation() {
    let target = ElfTarget::RISCV32;
    let mut dynamic = tags(target.class(), DT_REL, RELVA, 1);
    dynamic.extend(tags(target.class(), DT_RELA, RELVA + 0x100, 1));
    dynamic.push((DT_NULL, 0));
    let fixture = Fixture::new(target, &dynamic);
    let state = Rc::new(State::default());
    let error = failure(load(
        &fixture,
        LoadPurpose::Executable,
        LoadLimits::DEFAULT.with_max_relocations(1),
        state.clone(),
    ));
    assert!(matches!(
        error.context(),
        ErrorContext::Limit {
            resource: LimitKind::RelocationCount,
            actual: 2,
            maximum: 1
        }
    ));
    assert_eq!(state.prepares.get(), 0);
}

#[test]
fn empty_relocation_tables_do_not_require_a_backed_address() {
    let fixture = Fixture::new(
        ElfTarget::RISCV64,
        &[(DT_REL, 0), (DT_RELSZ, 0), (DT_RELENT, 16), (DT_NULL, 0)],
    );
    let image = load(
        &fixture,
        LoadPurpose::Executable,
        LoadLimits::DEFAULT.with_max_relocations(0),
        Rc::new(State::default()),
    )
    .unwrap();
    assert!(image.relocations().is_empty());
}

#[test]
fn plt_relocations_decode_with_or_without_immediate_binding() {
    for target in TARGETS {
        for kind in [DT_REL, DT_RELA] {
            for binding in [
                None,
                Some((DT_BIND_NOW, 0)),
                Some((DT_FLAGS, DF_BIND_NOW)),
                Some((DT_FLAGS_1, DF_1_NOW)),
            ] {
                let mut dynamic = vec![
                    (DT_JMPREL, RELVA),
                    (DT_PLTRELSZ, relocation_size(target.class(), kind)),
                    (DT_PLTREL, kind),
                ];
                dynamic.extend(binding);
                dynamic.push((DT_NULL, 0));
                let mut fixture = Fixture::new(target, &dynamic);
                fixture.relocation(RELVA, kind, TARGET, 0, 2, -1);
                let state = Rc::new(State::default());
                let result = load(
                    &fixture,
                    LoadPurpose::Executable,
                    LoadLimits::DEFAULT,
                    state.clone(),
                );
                assert_eq!(result.unwrap().relocations().len(), 1);
            }
        }
    }
}

#[test]
fn plt_overlap_is_decoded_once_and_misaligned_overlap_is_rejected() {
    let target = ElfTarget::RISCV32;
    for displacement in [0, 8, 1] {
        let mut dynamic = tags(target.class(), DT_REL, RELVA, 2);
        dynamic.extend([
            (DT_JMPREL, RELVA + displacement),
            (DT_PLTRELSZ, 8),
            (DT_PLTREL, DT_REL),
            (DT_BIND_NOW, 0),
            (DT_NULL, 0),
        ]);
        let mut fixture = Fixture::new(target, &dynamic);
        fixture.relocation(RELVA, DT_REL, TARGET, 0, 2, 0);
        fixture.relocation(RELVA + 8, DT_REL, TARGET + 4, 0, 2, 0);
        let result = load(
            &fixture,
            LoadPurpose::Executable,
            LoadLimits::DEFAULT.with_max_relocations(2),
            Rc::new(State::default()),
        );
        if displacement == 1 {
            assert_eq!(failure(result).kind(), LoadErrorKind::BadElf);
        } else {
            assert_eq!(result.unwrap().relocations().len(), 2);
        }
    }
}

#[test]
fn local_relocation_does_not_follow_unconsumed_linker_tables() {
    for target in TARGETS {
        let fixture = Fixture::new(
            target,
            &[
                (DT_STRTAB, 0x1800),
                (DT_SONAME, 17),
                (DT_SYMTAB, 0x1800),
                (DT_SYMENT, 1),
                (DT_HASH, 0x28fc),
                (DT_GNU_HASH, 0x28fc),
                (DT_NULL, 0),
            ],
        );
        let state = Rc::new(State::default());
        let decoded = load(
            &fixture,
            LoadPurpose::Executable,
            LoadLimits::DEFAULT,
            state.clone(),
        )
        .unwrap();
        assert!(decoded.relocations().is_empty());
        assert_eq!(state.reads.get(), 0);
    }
}

#[test]
fn decoding_read_failure_preserves_context_and_drops_the_allocation_once() {
    let target = ElfTarget::RISCV32;
    let mut dynamic = tags(target.class(), DT_REL, RELVA, 2);
    dynamic.push((DT_NULL, 0));
    let mut fixture = Fixture::new(target, &dynamic);
    fixture.relocation(RELVA, DT_REL, TARGET, 0, 2, 0);
    fixture.relocation(RELVA + 8, DT_REL, TARGET + 4, 0, 2, 0);
    let state = Rc::new(State::default());
    state.fail_read.set(Some(2));
    let error = failure(load(
        &fixture,
        LoadPurpose::Executable,
        LoadLimits::DEFAULT,
        state.clone(),
    ));
    assert_eq!(error.kind(), LoadErrorKind::Io);
    assert_eq!(error.stage(), Some(LoadStage::Decode));
    assert!(matches!(
        error.context(),
        ErrorContext::DynamicTag {
            tag: DT_REL,
            value: 0x1408
        }
    ));
    assert_eq!(state.drops.get(), 1);
    assert_eq!(state.live.get(), 0);
    assert_eq!(state.reader_drops.get(), 1);
}

#[test]
fn static_images_decode_without_dynamic_metadata() {
    let mut fixture = Fixture::new(ElfTarget::RISCV32, &[(DT_NULL, 0)]);
    fixture.ph(2, 0, 0);
    let image = load(
        &fixture,
        LoadPurpose::Executable,
        LoadLimits::DEFAULT,
        Rc::new(State::default()),
    )
    .unwrap();
    assert!(image.dynamic().is_none());
    assert!(image.relocations().is_empty());
}
