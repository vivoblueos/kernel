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

//! Startup data for a demand-backed, inactive initial user stack.

use super::{PageState, RegionState, UserStackStart};
use crate::{
    error,
    loader::startup::stack::{StackError, StartupPlan},
    mm::paging::FrameAllocator,
};
use blueos_header::startup::StartupArguments;

impl<F: FrameAllocator> PageState<F> {
    pub(super) fn build_startup_stack(
        &mut self,
        regions: &RegionState,
        args: &StartupArguments<'_, [u8]>,
    ) -> Result<UserStackStart, error::Error> {
        let layout = regions.user_stack.ok_or(error::code::ENOENT)?;
        let plan =
            StartupPlan::new(layout.bottom(), layout.top(), args).map_err(|error| match error {
                StackError::InvalidArguments => error::code::EINVAL,
                StackError::TooSmall => error::code::ENOSPC,
            })?;
        // Back only pages touched by the startup image. Check the whole image
        // before modifying a byte; the caller holds the page-table lock throughout.
        self.prepare_stack_write(regions, plan.sp(), layout.top() - plan.sp())?;
        plan.write(|address, bytes| self.write_user_stack(regions, address, bytes))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mm::{
        address_space::AddressSpace,
        kernel_phys_to_virt,
        paging::{
            first_fit::{tests::Fixture, FrameState},
            PageFormat,
        },
        VirtualAddress,
    };
    use alloc::{vec, vec::Vec};
    use blueos_header::startup::{
        auxv::{AT_EXECFN, AT_NULL, AT_RANDOM},
        AuxvEntry, STACK_ALIGNMENT,
    };
    use blueos_test_macro::test;

    const WORD: usize = core::mem::size_of::<usize>();
    const P: usize = 4096;
    const TOP: usize = 0x40000;
    const EMPTY_ARGS: StartupArguments<'static, [u8]> = StartupArguments {
        argv: &[],
        envp: &[],
        auxv: &[],
        execfn: None,
        random: None,
    };

    fn read_bytes<F: FrameAllocator>(
        state: &PageState<F>,
        mut address: usize,
        mut len: usize,
    ) -> Vec<u8> {
        let mut result = Vec::with_capacity(len);
        while len != 0 {
            let chunk = (P - address % P).min(len);
            let physical = state.mapper.translate(address).unwrap();
            let pointer = kernel_phys_to_virt(physical).into_raw() as *const u8;
            // SAFETY: tests hold the inactive state with exclusive ownership
            // of live backing; the chunk stays inside this translated page.
            result.extend_from_slice(unsafe { core::slice::from_raw_parts(pointer, chunk) });
            address += chunk;
            len -= chunk;
        }
        result
    }

    fn read_word<F: FrameAllocator>(state: &PageState<F>, address: usize) -> usize {
        usize::from_ne_bytes(read_bytes(state, address, WORD).try_into().unwrap())
    }

    #[test]
    fn user_stack_write_crosses_fragmented_frames_and_checks_bounds() {
        let mut frames = [FrameState::Reserved; 16];
        for index in (0..16).step_by(2) {
            frames[index] = FrameState::Free;
        }
        let fixture = Fixture::new(frames);
        let allocator = fixture.frame_allocator();
        let mut regions = RegionState::default();
        let mut state = PageState::new(allocator).unwrap();
        let layout = regions.init_user_stack(TOP, 2 * P).unwrap();
        assert!(state.mapper.translate(layout.bottom()).is_none());
        assert!(state.mapper.translate(layout.bottom() + P).is_none());
        let before = allocator.frame_stats().unwrap();
        let destination = layout.bottom() + P - 3;
        state
            .write_user_stack(&regions, destination, b"cross-page")
            .unwrap();
        let first = state.mapper.translate(layout.bottom()).unwrap().into_raw();
        let second = state
            .mapper
            .translate(layout.bottom() + P)
            .unwrap()
            .into_raw();
        assert_ne!(first + P, second);
        assert_eq!(read_bytes(&state, destination - 1, 12), b"\0cross-page\0");
        state
            .write_user_stack(&regions, layout.bottom(), b"B")
            .unwrap();
        state
            .write_user_stack(&regions, layout.top() - 1, b"T")
            .unwrap();
        state.write_user_stack(&regions, layout.top(), b"").unwrap();
        let after_writes = allocator.frame_stats().unwrap();
        let original = read_bytes(&state, layout.bottom(), layout.size());
        for (address, bytes) in [
            (layout.guard_start(), &b"x"[..]),
            (layout.bottom() - 1, &b"xx"[..]),
            (layout.top() - 1, &b"xx"[..]),
            (layout.top(), &b"x"[..]),
            (layout.top() + 1, &b""[..]),
            (usize::MAX, &b"xx"[..]),
        ] {
            assert_eq!(
                state.write_user_stack(&regions, address, bytes),
                Err(error::code::EINVAL)
            );
        }
        assert_eq!(read_bytes(&state, layout.bottom(), layout.size()), original);
        assert!(state.mapper.translate(layout.guard_start()).is_none());
        assert!(after_writes.allocated > before.allocated);
        assert_eq!(allocator.frame_stats().unwrap(), after_writes);
        drop(state);
        assert_eq!(allocator.frame_stats().unwrap().free, 8);
    }

    #[test]
    fn user_stack_startup_requires_an_initialized_stack() {
        let fixture = Fixture::new([FrameState::Free; 16]);
        let allocator = fixture.frame_allocator();
        let regions = RegionState::default();
        let mut state = PageState::new(allocator).unwrap();
        let before = allocator.frame_stats().unwrap();
        assert_eq!(
            state.write_user_stack(&regions, TOP, b""),
            Err(error::code::ENOENT)
        );
        assert_eq!(
            state.build_startup_stack(&regions, &EMPTY_ARGS),
            Err(error::code::ENOENT)
        );
        assert!(regions.vmas.is_empty());
        assert_eq!(allocator.frame_stats().unwrap(), before);
    }

    #[test]
    fn user_stack_kernel_writes_back_only_the_pages_they_touch() {
        let fixture = Fixture::new([FrameState::Free; 16]);
        let mut regions = RegionState::default();
        let mut state = PageState::new(fixture.frame_allocator()).unwrap();
        let layout = regions.init_user_stack(TOP, 2 * P).unwrap();
        state
            .write_user_stack(&regions, TOP - P - 2, b"AB")
            .unwrap();
        // SAFETY: the fixture exclusively owns this never-active space. Remove
        // a resident page to check that a later kernel write can back it again.
        unsafe {
            state
                .mapper
                .release_owned_range(VirtualAddress::new(TOP - P), P, || {})
        };
        state
            .write_user_stack(&regions, TOP - P - 2, b"xxxx")
            .unwrap();
        assert_eq!(read_bytes(&state, TOP - P - 2, 4), b"xxxx");
        let long = vec![b'x'; P];
        state
            .build_startup_stack(
                &regions,
                &StartupArguments {
                    argv: &[&long],
                    ..EMPTY_ARGS
                },
            )
            .unwrap();
        assert!(state.mapper.translate(layout.bottom()).is_some());
        drop(state);
        assert_eq!(fixture.frame_allocator().frame_stats().unwrap().free, 16);
    }

    #[test]
    fn user_stack_startup_encodes_arguments_environment_and_auxiliary_vector() {
        let fixture = Fixture::new([FrameState::Free; 16]);
        let allocator = fixture.frame_allocator();
        let mut regions = RegionState::default();
        let mut state = PageState::new(allocator).unwrap();
        let layout = regions.init_user_stack(TOP, 3 * P).unwrap();
        let long = vec![b'x'; P + 31];
        let before = allocator.frame_stats().unwrap();
        let start = state
            .build_startup_stack(
                &regions,
                &StartupArguments {
                    argv: &[b"/bin/init", &long, b""],
                    envp: &[b"MODE=test", b"RAW=\xff"],
                    auxv: &[(6, P).into(), (9, 0x10000).into()],
                    ..EMPTY_ARGS
                },
            )
            .unwrap();
        assert_eq!(start.sp() % 16, 0);
        assert!(start.sp() >= layout.bottom());
        assert_eq!(start.argc(), 3);
        assert_eq!(read_word(&state, start.sp()), 3);
        assert_eq!(start.argv(), start.sp() + WORD);
        for (index, string) in [&b"/bin/init"[..], &long, &b""[..]].iter().enumerate() {
            let pointer = read_word(&state, start.argv() + index * WORD);
            assert!(pointer >= start.sp() && pointer < TOP);
            assert_eq!(read_bytes(&state, pointer, string.len()), *string);
            assert_eq!(read_bytes(&state, pointer + string.len(), 1), [0]);
        }
        assert_eq!(read_word(&state, start.argv() + 3 * WORD), 0);
        assert_eq!(start.envp(), start.argv() + 4 * WORD);
        for (index, string) in [&b"MODE=test"[..], &b"RAW=\xff"[..]].iter().enumerate() {
            let pointer = read_word(&state, start.envp() + index * WORD);
            assert_eq!(read_bytes(&state, pointer, string.len()), *string);
            assert_eq!(read_bytes(&state, pointer + string.len(), 1), [0]);
        }
        assert_eq!(read_word(&state, start.envp() + 2 * WORD), 0);
        assert_eq!(start.auxv(), start.envp() + 3 * WORD);
        for (index, word) in [6, P, 9, 0x10000, 0, 0].into_iter().enumerate() {
            assert_eq!(read_word(&state, start.auxv() + index * WORD), word);
        }
        let lowest_string = read_word(&state, start.envp() + WORD);
        let frame_end = start.auxv() + 6 * WORD;
        assert!(lowest_string - frame_end < 16);
        assert!(read_bytes(&state, frame_end, lowest_string - frame_end)
            .iter()
            .all(|b| *b == 0));
        assert!(state.mapper.translate(layout.guard_start()).is_none());
        let after = allocator.frame_stats().unwrap();
        assert!(after.allocated > before.allocated);
        assert_eq!(
            state
                .mapper
                .next_managed_range(layout.bottom()..layout.top()),
            Some(layout.bottom() + P..layout.top())
        );
        assert!(state.mapper.translate(layout.bottom()).is_none());
        assert!(state.mapper.translate(layout.bottom() + P).is_some());
        assert!(state.mapper.translate(layout.bottom() + 2 * P).is_some());
    }

    #[test]
    fn user_stack_startup_copies_execfn_and_random_bytes() {
        let fixture = Fixture::new([FrameState::Free; 16]);
        let mut regions = RegionState::default();
        let mut state = PageState::new(fixture.frame_allocator()).unwrap();
        regions.init_user_stack(TOP, P).unwrap();
        let random = core::array::from_fn(|index| index as u8);
        let args = StartupArguments::<[u8]> {
            argv: &[b"init"],
            envp: &[],
            auxv: &[],
            execfn: Some(b"/bin/init"),
            random: Some(&random),
        };
        let start = state.build_startup_stack(&regions, &args).unwrap();
        let auxv = start.auxv();
        assert_eq!(start.sp() % STACK_ALIGNMENT, 0);
        assert_eq!(read_word(&state, auxv), AT_EXECFN);
        let execfn = read_word(&state, auxv + WORD);
        assert_eq!(read_bytes(&state, execfn, 10), b"/bin/init\0");
        assert_eq!(read_word(&state, auxv + 2 * WORD), AT_RANDOM);
        let random_address = read_word(&state, auxv + 3 * WORD);
        assert_eq!(read_bytes(&state, random_address, random.len()), random);
        assert_eq!(read_word(&state, auxv + 4 * WORD), AT_NULL);
        assert_eq!(read_word(&state, auxv + 5 * WORD), 0);
        let duplicate = StartupArguments {
            auxv: &[AuxvEntry {
                key: AT_RANDOM,
                value: 1,
            }],
            ..args
        };
        assert_eq!(
            state.build_startup_stack(&regions, &duplicate),
            Err(error::code::EINVAL)
        );
        assert_eq!(read_bytes(&state, random_address, random.len()), random);
    }

    #[test]
    fn user_stack_startup_empty_tables_and_rebuild_clear_padding() {
        let fixture = Fixture::new([FrameState::Free; 16]);
        let mut regions = RegionState::default();
        let mut state = PageState::new(fixture.frame_allocator()).unwrap();
        regions.init_user_stack(TOP, P).unwrap();
        state
            .write_user_stack(&regions, TOP - 64, &[0xa5; 64])
            .unwrap();
        let start = state.build_startup_stack(&regions, &EMPTY_ARGS).unwrap();
        assert_eq!(start.argc(), 0);
        assert_eq!(start.sp(), TOP - 48);
        assert_eq!(read_bytes(&state, start.sp(), 48), vec![0; 48]);
        let second = state
            .build_startup_stack(
                &regions,
                &StartupArguments {
                    argv: &[b"init"],
                    ..EMPTY_ARGS
                },
            )
            .unwrap();
        assert_eq!(second.argc(), 1);
        assert_eq!(read_word(&state, second.sp()), 1);
        let pointer = read_word(&state, second.argv());
        assert_eq!(read_bytes(&state, pointer, 5), b"init\0");
        assert_eq!(second.sp() % 16, 0);
    }

    #[test]
    fn user_stack_startup_invalid_inputs_preserve_previous_image() {
        let fixture = Fixture::new([FrameState::Free; 16]);
        let mut regions = RegionState::default();
        let mut state = PageState::new(fixture.frame_allocator()).unwrap();
        let layout = regions.init_user_stack(TOP, P).unwrap();
        state
            .build_startup_stack(
                &regions,
                &StartupArguments {
                    argv: &[b"init"],
                    envp: &[b"A=B"],
                    auxv: &[(6, P).into()],
                    ..EMPTY_ARGS
                },
            )
            .unwrap();
        let original = read_bytes(&state, layout.bottom(), P);
        assert_eq!(
            state.build_startup_stack(
                &regions,
                &StartupArguments {
                    argv: &[b"a\0b"],
                    ..EMPTY_ARGS
                }
            ),
            Err(error::code::EINVAL)
        );
        assert_eq!(
            state.build_startup_stack(
                &regions,
                &StartupArguments {
                    envp: &[b"A=\0"],
                    ..EMPTY_ARGS
                }
            ),
            Err(error::code::EINVAL)
        );
        assert_eq!(
            state.build_startup_stack(
                &regions,
                &StartupArguments {
                    auxv: &[(0, 1).into()],
                    ..EMPTY_ARGS
                }
            ),
            Err(error::code::EINVAL)
        );
        assert_eq!(read_bytes(&state, layout.bottom(), P), original);
        assert_eq!(regions.vmas.len(), 2);
    }

    #[test]
    fn user_stack_startup_exact_capacity_and_overflow_preserve_guard() {
        let fixture = Fixture::new([FrameState::Free; 16]);
        let mut regions = RegionState::default();
        let mut state = PageState::new(fixture.frame_allocator()).unwrap();
        let layout = regions.init_user_stack(TOP, P).unwrap();
        // One argv entry uses six words, plus the string's terminating NUL.
        let mut argument = vec![b'x'; P - 6 * WORD - 1];
        let start = state
            .build_startup_stack(
                &regions,
                &StartupArguments {
                    argv: &[&argument],
                    ..EMPTY_ARGS
                },
            )
            .unwrap();
        assert_eq!(start.sp(), layout.bottom());
        let original = read_bytes(&state, layout.bottom(), P);
        argument.push(b'x');
        assert_eq!(
            state.build_startup_stack(
                &regions,
                &StartupArguments {
                    argv: &[&argument],
                    ..EMPTY_ARGS
                }
            ),
            Err(error::code::ENOSPC)
        );
        let oversized = vec![b'x'; P + 1];
        assert_eq!(
            state.build_startup_stack(
                &regions,
                &StartupArguments {
                    argv: &[&oversized],
                    ..EMPTY_ARGS
                }
            ),
            Err(error::code::ENOSPC)
        );
        assert_eq!(read_bytes(&state, layout.bottom(), P), original);
        assert!(state.mapper.translate(layout.guard_start()).is_none());
    }

    #[test]
    fn user_stack_startup_public_api_keeps_cpu_tables_inactive() {
        use aarch64_cpu::registers::{TTBR0_EL1, TTBR1_EL1};
        use tock_registers::interfaces::Readable;
        let before = (TTBR0_EL1.get(), TTBR1_EL1.get());
        let space = AddressSpace::new().unwrap();
        let layout = space.init_user_stack(2 * P).unwrap();
        space.write_user_stack(layout.top() - 1, b"x").unwrap();
        let start = space
            .build_user_stack(&StartupArguments {
                argv: &[b"init"],
                envp: &[b"A=B"],
                auxv: &[(6, P).into()],
                ..EMPTY_ARGS
            })
            .unwrap();
        assert_eq!(start.argc(), 1);
        assert_eq!(start.sp() % 16, 0);
        assert_eq!(read_word(&space.pages.irqsave_read(), start.sp()), 1);
        assert_eq!(space.user_stack(), Some(layout));
        assert_eq!((TTBR0_EL1.get(), TTBR1_EL1.get()), before);
        assert_eq!(crate::arch::page::PageEntry::PAGE_SIZE, P);
    }
}
