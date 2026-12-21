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

//! Complete standalone loading through the crate-root API and host traits.

use super::{
    failure, tags, Allocation, Allocator, Fixture, Input, State, BASE, RELVA, STRVA, TARGET,
    TARGETS,
};
use crate::{
    error::{ErrorContext, HeaderField, LoadErrorKind, LoadStage},
    load_elf, load_executable,
    memory::{AllocationOffset, ImageLayout, ProtectionLevel, TargetAddress, TargetRange},
    plan_executable,
    tests::support::SliceElfReader,
    CodeCache, ElfClass, ElfReader, ElfTarget, ImageAllocator, ImageMapping, LoadError, LoadLimits,
    LoadPurpose, LoadRequest, LoadResult, LoadedImage,
};
use alloc::{rc::Rc, vec::Vec};
use blueos_test_macro::test;
use goblin::elf::{
    dynamic::{
        DT_FINI, DT_INIT, DT_INIT_ARRAY, DT_INIT_ARRAYSZ, DT_JMPREL, DT_NEEDED, DT_NULL, DT_PLTREL,
        DT_PLTRELSZ, DT_RELA, DT_STRSZ, DT_STRTAB, DT_VERNEED,
    },
    header::ET_EXEC,
    program_header::{PT_GNU_RELRO, PT_INTERP, PT_NOTE, PT_TLS},
    reloc::{R_AARCH64_GLOB_DAT, R_AARCH64_RELATIVE, R_RISCV_JUMP_SLOT, R_RISCV_RELATIVE},
};

struct Cache {
    state: Rc<State>,
    ranges: Vec<TargetRange>,
    fail: bool,
}

impl Cache {
    fn new(state: Rc<State>) -> Self {
        Self {
            state,
            ranges: Vec::new(),
            fail: false,
        }
    }
}

impl CodeCache for Cache {
    fn synchronize(&mut self, range: TargetRange) -> LoadResult<()> {
        assert_eq!(self.state.live.get(), 1);
        self.ranges.push(range);
        if self.fail {
            return Err(LoadError::new(LoadErrorKind::Backend, ErrorContext::None));
        }
        Ok(())
    }
}

fn request(target: ElfTarget) -> LoadRequest {
    LoadRequest::new(target, LoadLimits::DEFAULT)
}

fn relative(target: ElfTarget) -> u32 {
    if target.machine() == ElfTarget::AARCH64.machine() {
        R_AARCH64_RELATIVE
    } else {
        R_RISCV_RELATIVE
    }
}

fn interpreted_executable(target: ElfTarget) -> Fixture {
    let mut executable = Fixture::new(target, &[(DT_NEEDED, 1), (DT_NULL, 0)]);
    let path = c"lib/ld.so";
    let path_bytes = path.to_bytes_with_nul();
    executable.number(16, u64::from(ET_EXEC), 2);
    executable.ph(0, 1, 0);
    executable.ph(0, 3, 0x300);
    executable.ph(0, 4, 0x300);
    executable.entry(BASE + 0x200);
    executable.add_metadata_header(PT_INTERP);
    executable.ph(3, 1, 0x180);
    executable.ph(3, 3, path_bytes.len() as u64);
    executable.ph(3, 4, path_bytes.len() as u64);
    executable.bytes[0x180..0x180 + path_bytes.len()].copy_from_slice(path_bytes);
    executable
}

#[derive(Default)]
struct Publication {
    ranges: Vec<TargetRange>,
    fail_at: Option<usize>,
}

impl CodeCache for Publication {
    fn synchronize(&mut self, range: TargetRange) -> LoadResult<()> {
        self.ranges.push(range);
        if self.fail_at == Some(self.ranges.len()) {
            return Err(LoadError::new(LoadErrorKind::Backend, ErrorContext::None));
        }
        Ok(())
    }
}

#[test]
fn interpreted_main_requires_fully_file_backed_headers_during_planning() {
    for target in TARGETS {
        let (start, stride) = match target.class() {
            ElfClass::Elf32 => (52, 32),
            ElfClass::Elf64 => (64, 56),
        };
        let end = start + 4 * stride;
        // The table may be absent, or have its last byte in BSS.
        for (offset, filesz) in [(0x200, 0x100), (0, end - 1)] {
            let mut executable = interpreted_executable(target);
            executable.ph(0, 1, offset);
            executable.ph(0, 3, filesz);
            let state = Rc::new(State::default());
            let error = failure(plan_executable(
                Input {
                    fixture: &executable,
                    state: state.clone(),
                },
                request(target),
                16,
            ));
            assert_eq!(error.stage(), Some(LoadStage::Plan));
            assert_eq!(error.kind(), LoadErrorKind::BadElf);
            assert!(matches!(
                error.context(),
                ErrorContext::HeaderField { field: HeaderField::ProgramHeaderTable, value }
                    if *value == start
            ));
            assert_eq!(state.reader_drops.get(), 1);
            assert_eq!(state.dynamic_reads.get(), 0);
        }
    }
}

#[test]
fn interpreted_main_rejects_misaligned_at_phdr_during_planning() {
    let target = ElfTarget::AARCH64;
    let mut executable = interpreted_executable(target);
    // Shift the entire table one byte while keeping all PT_LOAD ranges valid.
    executable.bytes.copy_within(64..64 + 4 * 56, 65);
    executable.word(32, 65);
    let error = failure(plan_executable(
        SliceElfReader::new(&executable.bytes),
        request(target),
        16,
    ));
    assert_eq!(error.stage(), Some(LoadStage::Plan));
    assert_eq!(error.kind(), LoadErrorKind::InvalidAlignment);
    assert!(matches!(
        error.context(),
        ErrorContext::HeaderField {
            field: HeaderField::ProgramHeaderTable,
            value: 65
        }
    ));
}

#[test]
fn interpreted_main_resolves_headers_at_the_end_of_a_nonzero_file_range() {
    for target in TARGETS {
        let (start, stride) = match target.class() {
            ElfClass::Elf32 => (52, 32),
            ElfClass::Elf64 => (64, 56),
        };
        // The table is word-aligned even though the segment starts at BASE + 1.
        let offset = 0x21;
        let mut executable = interpreted_executable(target);
        executable.ph(0, 1, offset);
        executable.ph(0, 2, BASE + 1);
        executable.ph(0, 3, start + 4 * stride - offset);
        // The interpreter itself has no mapped program header table.
        let interpreter = Fixture::new(target, &[(DT_NULL, 0)]);
        let plan =
            plan_executable(SliceElfReader::new(&executable.bytes), request(target), 16).unwrap();
        let loaded = load_executable(
            plan,
            Some(SliceElfReader::new(&interpreter.bytes)),
            Allocator {
                state: Rc::new(State::default()),
                base: 0x8000,
            },
            &mut Publication::default(),
        )
        .unwrap();
        let table = loaded.program_headers().unwrap();
        assert_eq!(table.address().get(), BASE + 1 + start - offset);
        assert_eq!(u64::from(table.entry_size()), stride);
        assert_eq!(table.count(), 4);
    }
}

#[test]
fn interpreted_load_maps_the_images_and_leaves_relocations_to_the_interpreter() {
    let target = ElfTarget::AARCH64;
    let executable = interpreted_executable(target);
    // The dynamic linker handles its own DT_RELR table and TLS.
    let mut interpreter = Fixture::new(target, &[(36, RELVA), (DT_NULL, 0)]);
    interpreter.add_metadata_header(PT_TLS);
    interpreter.entry(BASE + 0x40);

    let state = Rc::new(State::default());
    let mut cache = Publication::default();
    let plan = plan_executable(
        Input {
            fixture: &executable,
            state: state.clone(),
        },
        LoadRequest::new(target, LoadLimits::DEFAULT.with_max_dynamic_entries(0)),
        16,
    )
    .unwrap();
    assert_eq!(plan.interpreter_path(), Some(c"lib/ld.so"));
    assert_eq!(state.dynamic_reads.get(), 0);
    assert_eq!(state.live.get(), 0);
    let loaded = load_executable(
        plan,
        Some(Input {
            fixture: &interpreter,
            state: state.clone(),
        }),
        Allocator {
            state: state.clone(),
            base: 0x8000,
        },
        &mut cache,
    )
    .unwrap();
    assert_eq!(loaded.executable_entry().get(), BASE + 0x200);
    assert_eq!(loaded.program_headers().unwrap().address().get(), BASE + 64);
    assert_eq!(loaded.entry().get(), 0x8040);
    assert_eq!(loaded.interpreter_base().unwrap().get(), 0x8000 - BASE);
    assert_eq!(cache.ranges.len(), 2);
    assert_eq!(state.reads.get(), 0);
    assert_eq!(state.live.get(), 2);
    drop(loaded);
    assert_eq!(state.live.get(), 0);
}

#[test]
fn interpreted_load_leaves_dynamic_and_tls_ranges_to_the_interpreter() {
    let target = ElfTarget::AARCH64;
    let mut executable = interpreted_executable(target);
    // PT_DYNAMIC would fail local planning because p_filesz exceeds p_memsz.
    executable.ph(2, 4, 0);
    let mut interpreter = Fixture::new(target, &[(DT_NULL, 0)]);
    interpreter.add_metadata_header(PT_TLS);
    // No file reads or virtual address calculations should use this template.
    interpreter.ph(3, 1, u64::MAX);
    interpreter.ph(3, 2, u64::MAX);
    interpreter.ph(3, 3, 1);
    interpreter.ph(3, 4, 1);
    let plan =
        plan_executable(SliceElfReader::new(&executable.bytes), request(target), 16).unwrap();
    let loaded = load_executable(
        plan,
        Some(SliceElfReader::new(&interpreter.bytes)),
        Allocator {
            state: Rc::new(State::default()),
            base: 0x8000,
        },
        &mut Publication::default(),
    )
    .unwrap();
    assert_eq!(loaded.entry().get(), 0x8000);
}

#[test]
fn interpreted_elf32_reports_the_load_bias_in_the_target_word_size() {
    let target = ElfTarget::RISCV32;
    let mut executable = interpreted_executable(target);
    // Keep the main image above the interpreter's mapping.
    executable.ph(0, 2, 0x3000);
    executable.entry(0x3200);
    let interpreter = Fixture::new(target, &[(DT_NULL, 0)]);
    let plan =
        plan_executable(SliceElfReader::new(&executable.bytes), request(target), 16).unwrap();
    let loaded = load_executable(
        plan,
        Some(SliceElfReader::new(&interpreter.bytes)),
        Allocator {
            state: Rc::new(State::default()),
            base: 0x400,
        },
        &mut Publication::default(),
    )
    .unwrap();
    assert_eq!(loaded.entry().get(), 0x400);
    assert_eq!(loaded.executable_entry().get(), 0x3200);
    assert_eq!(loaded.interpreter_base().unwrap().get(), 0xffff_f400);
}

#[test]
fn duplicate_interpreters_are_rejected_before_reading_the_path() {
    let target = ElfTarget::AARCH64;
    let mut executable = interpreted_executable(target);
    // Header 2 would fail pathname validation if read before checking header 3.
    executable.ph(2, 0, u64::from(PT_INTERP));
    executable.ph(2, 3, 0);
    let error = failure(plan_executable(
        SliceElfReader::new(&executable.bytes),
        request(target),
        16,
    ));
    assert_eq!(error.stage(), Some(LoadStage::Plan));
    assert_eq!(error.kind(), LoadErrorKind::BadElf);
    assert!(matches!(
        error.context(),
        ErrorContext::ProgramHeader {
            index: 3,
            field: crate::error::ProgramHeaderField::Type,
            value,
        } if *value == u64::from(PT_INTERP)
    ));
}

#[test]
fn invalid_or_nested_interpreters_fail_before_mapping() {
    let target = ElfTarget::AARCH64;
    let executable = interpreted_executable(target);
    let plan =
        plan_executable(SliceElfReader::new(&executable.bytes), request(target), 16).unwrap();
    let state = Rc::new(State::default());
    let error = failure(load_executable(
        plan,
        Some(SliceElfReader::new(&executable.bytes)),
        Allocator {
            state: state.clone(),
            base: 0x8000,
        },
        &mut Publication::default(),
    ));
    assert_eq!(error.kind(), LoadErrorKind::Unsupported);
    assert_eq!(error.stage(), Some(LoadStage::Plan));
    assert_eq!(state.prepares.get(), 0);

    let mut malformed = executable;
    // PT_INTERP must be exactly one nonempty, NUL-terminated path.
    malformed.bytes[0x181] = 0;
    let error = failure(plan_executable(
        SliceElfReader::new(&malformed.bytes),
        request(target),
        16,
    ));
    assert_eq!(error.kind(), LoadErrorKind::BadElf);
    assert_eq!(error.stage(), Some(LoadStage::Plan));
}

#[test]
fn interpreter_can_apply_page_rounded_relro() {
    let target = ElfTarget::AARCH64;
    let executable = interpreted_executable(target);
    let mut interpreter = Fixture::new(target, &[(DT_NULL, 0)]);
    interpreter.add_metadata_header(PT_GNU_RELRO);
    interpreter.ph(3, 2, super::DYNVA);
    // The last writable PT_LOAD ends partway through this page.
    interpreter.ph(3, 4, 0x1000);
    let state = Rc::new(State::default());
    let plan =
        plan_executable(SliceElfReader::new(&executable.bytes), request(target), 16).unwrap();
    let loaded = load_executable(
        plan,
        Some(SliceElfReader::new(&interpreter.bytes)),
        Allocator {
            state: state.clone(),
            base: 0x8000,
        },
        &mut Publication::default(),
    )
    .unwrap();
    // Both images only revoke the reservation and restore the two PT_LOADs.
    assert_eq!(state.protects.get(), 6);
    drop(loaded);
    assert_eq!(state.drops.get(), 2);
}

#[test]
fn interpreted_failures_release_both_images_and_readers() {
    let target = ElfTarget::AARCH64;
    let executable = interpreted_executable(target);
    let interpreter = Fixture::new(target, &[(DT_NULL, 0)]);
    for stage in [LoadStage::Allocate, LoadStage::Map, LoadStage::Seal] {
        let state = Rc::new(State::default());
        let mut cache = Publication::default();
        let mut base = 0x8000;
        match stage {
            LoadStage::Allocate => base = BASE,
            // Two code chunks and five data chunks precede the interpreter.
            LoadStage::Map => state.fail_write.set(Some(8)),
            LoadStage::Seal => cache.fail_at = Some(2),
            _ => unreachable!(),
        }
        let plan = plan_executable(
            Input {
                fixture: &executable,
                state: state.clone(),
            },
            request(target),
            16,
        )
        .unwrap();
        let error = failure(load_executable(
            plan,
            Some(Input {
                fixture: &interpreter,
                state: state.clone(),
            }),
            Allocator {
                state: state.clone(),
                base,
            },
            &mut cache,
        ));
        assert_eq!(error.stage(), Some(stage));
        assert_eq!(state.reader_drops.get(), 2);
        assert_eq!(state.live.get(), 0);
        assert_eq!(state.drops.get(), 2);
        if stage == LoadStage::Allocate {
            assert_eq!(error.kind(), LoadErrorKind::IncorrectLayout);
            assert_eq!(state.writes.get(), 7);
        }
        assert_eq!(
            cache.ranges.len(),
            if stage == LoadStage::Seal { 2 } else { 0 }
        );
    }
}

#[test]
fn standalone_load_finishes_relocation_and_retains_lifecycle_and_backing() {
    const ARRAY: u64 = 0x2600;
    for target in TARGETS {
        let word = if target.class() == ElfClass::Elf32 {
            4
        } else {
            8
        };
        let mut dynamic = tags(target.class(), DT_RELA, RELVA, 2);
        dynamic.extend([
            (DT_INIT, BASE + 8),
            (DT_INIT_ARRAY, ARRAY),
            (DT_INIT_ARRAYSZ, word),
            (DT_FINI, BASE + 0x20),
            (DT_NULL, 0),
        ]);
        let mut fixture = Fixture::new(target, &dynamic);
        let stride = super::relocation_size(target.class(), DT_RELA);
        fixture.relocation(
            RELVA,
            DT_RELA,
            TARGET,
            0,
            relative(target),
            (BASE + 0x30) as i64,
        );
        fixture.relocation(
            RELVA + stride,
            DT_RELA,
            ARRAY,
            0,
            relative(target),
            (BASE + 0x10) as i64,
        );
        let state = Rc::new(State::default());
        let mut cache = Cache::new(state.clone());
        let image: LoadedImage<Allocation> = load_elf(
            Input {
                fixture: &fixture,
                state: state.clone(),
            },
            request(target),
            Allocator {
                state: state.clone(),
                base: 0x8000,
            },
            &mut cache,
        )
        .unwrap();
        assert_eq!(image.entry(), Some(TargetAddress::new(0x8000)));
        assert_eq!(image.allocation().base().get(), 0x8000);
        assert_eq!(image.protection_level(), ProtectionLevel::LogicalOnly);
        assert!(image.lifecycle().preinit().is_empty());
        assert_eq!(
            image.lifecycle().init(),
            [TargetAddress::new(0x8008), TargetAddress::new(0x8010)]
        );
        assert_eq!(image.lifecycle().fini(), [TargetAddress::new(0x8020)]);
        let offset = (TARGET - BASE) as usize;
        assert_eq!(
            &image.allocation().bytes[offset..offset + word as usize],
            &0x8030u64.to_le_bytes()[..word as usize]
        );
        assert_eq!(
            cache.ranges,
            [TargetRange::new(TargetAddress::new(0x8000), 0x100)]
        );
        assert_eq!(state.reader_drops.get(), 1);
        assert_eq!(state.live.get(), 1);
        assert_eq!(state.drops.get(), 0);
        drop(image);
        assert_eq!(state.live.get(), 0);
        assert_eq!(state.drops.get(), 1);
    }
}

#[test]
fn standalone_load_borrows_trait_objects_without_retaining_host_services() {
    let target = ElfTarget::RISCV32;
    let fixture = Fixture::new(target, &[(DT_NULL, 0)]);
    let state = Rc::new(State::default());
    let input = Input {
        fixture: &fixture,
        state: state.clone(),
    };
    let mut allocator = Allocator {
        state: state.clone(),
        base: 0x8000,
    };
    let mut cache = Cache::new(state.clone());
    let reader: &dyn ElfReader = &input;
    let memory: &mut dyn ImageAllocator<Allocation = Allocation> = &mut allocator;
    let code_cache: &mut dyn CodeCache = &mut cache;
    let image = load_elf(reader, request(target), memory, code_cache).unwrap();
    assert_eq!(state.reader_drops.get(), 0);
    drop(input);
    drop(allocator);
    drop(cache);
    assert_eq!(state.reader_drops.get(), 1);
    assert_eq!(state.live.get(), 1);
    assert_eq!(image.entry(), Some(TargetAddress::new(0x8000)));
    drop(image);
    assert_eq!(state.drops.get(), 1);
}

#[test]
fn standalone_load_accepts_a_host_slice_reader() {
    for target in TARGETS {
        let fixture = Fixture::new(target, &[(DT_NULL, 0)]);
        let state = Rc::new(State::default());
        let image = load_elf(
            SliceElfReader::new(&fixture.bytes),
            request(target),
            Allocator {
                state: state.clone(),
                base: 0x8000,
            },
            &mut Cache::new(state.clone()),
        )
        .unwrap();
        assert_eq!(image.entry(), Some(TargetAddress::new(0x8000)));
        assert_eq!(state.reader_drops.get(), 0);
        drop(image);
        assert_eq!(state.drops.get(), 1);
    }
}

#[test]
fn standalone_load_supports_fixed_exec_without_dynamic_metadata() {
    for target in TARGETS {
        let mut fixture = Fixture::new(target, &[(DT_NULL, 0)]);
        fixture.number(16, u64::from(ET_EXEC), 2);
        fixture.ph(2, 0, u64::from(PT_NOTE));
        let state = Rc::new(State::default());
        let mut cache = Cache::new(state.clone());
        let image = load_elf(
            SliceElfReader::new(&fixture.bytes),
            request(target),
            Allocator {
                state,
                base: 0x8000,
            },
            &mut cache,
        )
        .unwrap();
        assert_eq!(image.entry(), Some(TargetAddress::new(BASE)));
        assert_eq!(image.allocation().base().get(), BASE);
        assert!(image.lifecycle().init().is_empty());
        assert_eq!(
            cache.ranges,
            [TargetRange::new(TargetAddress::new(BASE), 0x100)]
        );
    }
}

#[test]
fn standalone_load_preserves_missing_and_zero_runtime_entries() {
    for target in TARGETS {
        let mut fixture = Fixture::new(target, &[(DT_INIT, BASE), (DT_NULL, 0)]);
        fixture.entry(0);
        let state = Rc::new(State::default());
        let image = load_elf(
            SliceElfReader::new(&fixture.bytes),
            request(target).with_purpose(LoadPurpose::SharedObject),
            Allocator {
                state: state.clone(),
                base: 0x8000,
            },
            &mut Cache::new(state),
        )
        .unwrap();
        assert_eq!(image.entry(), None);
        assert_eq!(image.lifecycle().init(), [TargetAddress::new(0x8000)]);
        drop(image);
        fixture.entry(BASE);
        let state = Rc::new(State::default());
        let image = load_elf(
            SliceElfReader::new(&fixture.bytes),
            request(target),
            Allocator {
                state: state.clone(),
                base: 0,
            },
            &mut Cache::new(state),
        )
        .unwrap();
        assert_eq!(image.entry(), Some(TargetAddress::new(0)));
        assert_eq!(image.lifecycle().init(), [TargetAddress::new(0)]);
    }
}

#[test]
fn standalone_load_rejects_dependencies_before_allocation() {
    for target in TARGETS {
        let fixture = Fixture::new(
            target,
            &[
                (DT_STRTAB, STRVA),
                (DT_STRSZ, super::STRINGS.len() as u64),
                (DT_NEEDED, 1),
                (DT_NULL, 0),
            ],
        );
        for purpose in [LoadPurpose::Executable, LoadPurpose::SharedObject] {
            let state = Rc::new(State::default());
            let mut cache = Cache::new(state.clone());
            let error = failure(load_elf(
                Input {
                    fixture: &fixture,
                    state: state.clone(),
                },
                request(target).with_purpose(purpose),
                Allocator {
                    state: state.clone(),
                    base: 0x8000,
                },
                &mut cache,
            ));
            assert_eq!(error.kind(), LoadErrorKind::Unsupported);
            assert_eq!(error.stage(), Some(LoadStage::Plan));
            assert!(matches!(
                error.context(),
                ErrorContext::DynamicTag {
                    tag: DT_NEEDED,
                    value: 1
                }
            ));
            assert_eq!(state.prepares.get(), 0);
            assert_eq!(state.writes.get(), 0);
            assert_eq!(state.reader_drops.get(), 1);
            assert!(cache.ranges.is_empty());
        }
    }
}

#[test]
fn standalone_load_ignores_unconsumed_metadata_and_applies_relative_relocations() {
    for target in TARGETS {
        let mut dynamic = tags(target.class(), DT_RELA, RELVA, 1);
        dynamic.extend([(DT_VERNEED, STRVA), (0x1234_5678, 1), (DT_NULL, 0)]);
        let mut fixture = Fixture::new(target, &dynamic);
        fixture.relocation(RELVA, DT_RELA, TARGET, 0, relative(target), BASE as i64);
        fixture.add_metadata_header(0x6000_0042);
        let state = Rc::new(State::default());
        let image = load_elf(
            SliceElfReader::new(&fixture.bytes),
            request(target),
            Allocator {
                state: state.clone(),
                base: 0x8000,
            },
            &mut Cache::new(state),
        )
        .unwrap();
        assert_eq!(image.entry(), Some(TargetAddress::new(0x8000)));
        assert_eq!(
            super::relocation::value(image.allocation(), target, TARGET),
            0x8000
        );
    }
}

#[test]
fn executable_without_interpreter_rejects_tls() {
    let target = ElfTarget::AARCH64;
    let mut fixture = Fixture::new(target, &[(DT_NULL, 0)]);
    fixture.add_metadata_header(PT_TLS);
    let error = failure(plan_executable(
        SliceElfReader::new(&fixture.bytes),
        request(target),
        16,
    ));
    assert_eq!(error.stage(), Some(LoadStage::Plan));
    assert_eq!(error.kind(), LoadErrorKind::Unsupported);
    assert!(matches!(
        error.context(),
        ErrorContext::ProgramHeader {
            index: 3,
            field: crate::error::ProgramHeaderField::UnsupportedTls,
            ..
        }
    ));
}

#[test]
fn standalone_load_rejects_runtime_requirements_before_allocation() {
    for kind in [PT_TLS, PT_INTERP] {
        let target = ElfTarget::RISCV32;
        let mut fixture = Fixture::new(target, &[(DT_NULL, 0)]);
        fixture.ph(2, 0, kind as u64);
        let state = Rc::new(State::default());
        // The generic planner can inspect an image for a different runtime.
        let _plan = super::plan(
            &fixture,
            LoadPurpose::Executable,
            LoadLimits::DEFAULT,
            state.clone(),
        )
        .unwrap();
        let error = failure(load_elf(
            SliceElfReader::new(&fixture.bytes),
            request(target),
            Allocator {
                state: state.clone(),
                base: 0x8000,
            },
            &mut Cache::new(state.clone()),
        ));
        assert_eq!(error.kind(), LoadErrorKind::Unsupported);
        assert_eq!(error.stage(), Some(LoadStage::Plan));
        assert!(
            matches!(error.context(), ErrorContext::ProgramHeader { index: 2, value, .. } if *value == u64::from(kind))
        );
        assert_eq!(state.prepares.get(), 0);
        assert_eq!(state.writes.get(), 0);
    }
}

#[test]
fn standalone_load_rejects_symbol_relocations_without_cache_publication() {
    for target in TARGETS {
        // Binding flags are absent. A symbol relocation still reaches the
        // relocation stage, where the standalone loader reports its type.
        let dynamic = [
            (DT_VERNEED, STRVA),
            (DT_JMPREL, RELVA),
            (DT_PLTREL, DT_RELA),
            (DT_PLTRELSZ, super::relocation_size(target.class(), DT_RELA)),
            (DT_NULL, 0),
        ];
        let mut fixture = Fixture::new(target, &dynamic);
        let kind = if target.machine() == ElfTarget::AARCH64.machine() {
            R_AARCH64_GLOB_DAT
        } else {
            R_RISCV_JUMP_SLOT
        };
        fixture.relocation(RELVA, DT_RELA, TARGET, 1, kind, 0);
        let state = Rc::new(State::default());
        let mut cache = Cache::new(state.clone());
        let error = failure(load_elf(
            Input {
                fixture: &fixture,
                state: state.clone(),
            },
            request(target),
            Allocator {
                state: state.clone(),
                base: 0x8000,
            },
            &mut cache,
        ));
        assert_eq!(error.kind(), LoadErrorKind::UnsupportedRelocation);
        assert_eq!(error.stage(), Some(LoadStage::Relocate));
        assert!(
            matches!(error.context(), ErrorContext::Relocation { raw_type, symbol_index: 1, .. } if *raw_type == kind)
        );
        assert_eq!(state.reader_drops.get(), 1);
        assert_eq!(state.drops.get(), 1);
        assert_eq!(state.live.get(), 0);
        assert!(cache.ranges.is_empty());
    }
}

#[test]
fn standalone_load_releases_reader_when_header_admission_fails() {
    let target = ElfTarget::RISCV32;
    let mut fixture = Fixture::new(target, &[(DT_NULL, 0)]);
    fixture.bytes[0] = 0;
    let state = Rc::new(State::default());
    let error = failure(load_elf(
        Input {
            fixture: &fixture,
            state: state.clone(),
        },
        request(target),
        Allocator {
            state: state.clone(),
            base: 0x8000,
        },
        &mut Cache::new(state.clone()),
    ));
    assert_eq!(error.kind(), LoadErrorKind::BadElf);
    assert_eq!(error.stage(), Some(LoadStage::Admit));
    assert_eq!(state.prepares.get(), 0);
    assert_eq!(state.reader_drops.get(), 1);
    assert_eq!(state.drops.get(), 0);
}

#[test]
fn standalone_load_releases_reader_when_allocation_fails() {
    struct FailingAllocator;
    impl ImageAllocator for FailingAllocator {
        type Allocation = Allocation;
        fn prepare_image(&mut self, _: &ImageLayout) -> LoadResult<Allocation> {
            Err(LoadError::new(LoadErrorKind::Backend, ErrorContext::None))
        }
    }
    let target = ElfTarget::RISCV32;
    let fixture = Fixture::new(target, &[(DT_NULL, 0)]);
    let state = Rc::new(State::default());
    let error = failure(load_elf(
        Input {
            fixture: &fixture,
            state: state.clone(),
        },
        request(target),
        FailingAllocator,
        &mut Cache::new(state.clone()),
    ));
    assert_eq!(error.stage(), Some(LoadStage::Allocate));
    assert_eq!(state.reader_drops.get(), 1);
    assert_eq!(state.live.get(), 0);
    assert_eq!(state.drops.get(), 0);
}

#[test]
fn standalone_load_releases_mapping_after_partial_copy_failure() {
    let target = ElfTarget::RISCV32;
    let fixture = Fixture::new(target, &[(DT_NULL, 0)]);
    let state = Rc::new(State::default());
    state.fail_write.set(Some(1));
    let mut cache = Cache::new(state.clone());
    let error = failure(load_elf(
        Input {
            fixture: &fixture,
            state: state.clone(),
        },
        request(target),
        Allocator {
            state: state.clone(),
            base: 0x8000,
        },
        &mut cache,
    ));
    assert_eq!(error.kind(), LoadErrorKind::Io);
    assert_eq!(error.stage(), Some(LoadStage::Map));
    assert_eq!(state.reader_drops.get(), 1);
    assert_eq!(state.drops.get(), 1);
    assert_eq!(state.live.get(), 0);
    assert!(cache.ranges.is_empty());
}

#[test]
fn standalone_load_preserves_decode_failure_and_releases_mapping() {
    let target = ElfTarget::RISCV32;
    let mut dynamic = tags(target.class(), DT_RELA, RELVA, 1);
    dynamic.push((DT_NULL, 0));
    let mut fixture = Fixture::new(target, &dynamic);
    fixture.relocation(RELVA, DT_RELA, TARGET, 0, relative(target), BASE as i64);
    let state = Rc::new(State::default());
    state.fail_read.set(Some(1));
    let mut cache = Cache::new(state.clone());
    let error = failure(load_elf(
        Input {
            fixture: &fixture,
            state: state.clone(),
        },
        request(target),
        Allocator {
            state: state.clone(),
            base: 0x8000,
        },
        &mut cache,
    ));
    assert_eq!(error.kind(), LoadErrorKind::Io);
    assert_eq!(error.stage(), Some(LoadStage::Decode));
    assert_eq!(state.drops.get(), 1);
    assert_eq!(state.live.get(), 0);
    assert!(cache.ranges.is_empty());
}

#[test]
fn standalone_load_releases_mapping_after_lifecycle_or_cache_failure() {
    let target = ElfTarget::RISCV32;
    for fail_cache in [false, true] {
        let fixture = Fixture::new(
            target,
            &[
                (DT_INIT, if fail_cache { BASE } else { BASE + 0x100 }),
                (DT_NULL, 0),
            ],
        );
        let state = Rc::new(State::default());
        let mut cache = Cache::new(state.clone());
        cache.fail = fail_cache;
        let error = failure(load_elf(
            Input {
                fixture: &fixture,
                state: state.clone(),
            },
            request(target),
            Allocator {
                state: state.clone(),
                base: 0x8000,
            },
            &mut cache,
        ));
        assert_eq!(error.stage(), Some(LoadStage::Seal));
        assert_eq!(
            error.kind(),
            if fail_cache {
                LoadErrorKind::Backend
            } else {
                LoadErrorKind::OutOfBounds
            }
        );
        assert_eq!(cache.ranges.len(), usize::from(fail_cache));
        assert_eq!(state.drops.get(), 1);
        assert_eq!(state.live.get(), 0);
    }
}

#[test]
fn standalone_slice_reader_validates_ranges_without_modifying_failed_reads() {
    let source = SliceElfReader::new(&[1, 2, 3]);
    assert_eq!(ElfReader::len(&source).unwrap(), 3);
    assert!(!ElfReader::is_empty(&source).unwrap());
    let mut destination = [0; 2];
    source.read_exact_at(1, &mut destination).unwrap();
    assert_eq!(destination, [2, 3]);
    source.read_exact_at(3, &mut []).unwrap();
    for offset in [2, 4, u64::MAX] {
        let mut destination = [0xaa; 2];
        let error = source.read_exact_at(offset, &mut destination).unwrap_err();
        assert_eq!(
            error.kind(),
            if offset == u64::MAX {
                LoadErrorKind::IntegerOverflow
            } else {
                LoadErrorKind::OutOfBounds
            }
        );
        assert_eq!(destination, [0xaa; 2]);
        assert!(
            matches!(error.context(), ErrorContext::FileRange {offset: value, len: 2, file_len: 3} if *value == offset)
        );
    }
    assert!(source.read_exact_at(4, &mut []).is_err());
}
