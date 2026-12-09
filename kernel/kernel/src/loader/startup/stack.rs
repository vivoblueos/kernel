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

//! Layout and encoding of a native ELF initial stack.

use blueos_header::startup::{
    auxv::{AT_EXECFN, AT_NULL, AT_RANDOM},
    AuxvEntry, StartupArguments, STACK_ALIGNMENT,
};
use core::{ffi::CStr, mem::size_of};

const WORD: usize = size_of::<usize>();

pub(crate) trait StackString {
    fn bytes(&self) -> &[u8];
}

impl StackString for CStr {
    fn bytes(&self) -> &[u8] {
        self.to_bytes()
    }
}

impl StackString for [u8] {
    fn bytes(&self) -> &[u8] {
        self
    }
}

#[derive(Debug)]
pub(crate) enum StackError {
    InvalidArguments,
    TooSmall,
}

/// Addresses in the target stack. The stack's owner keeps them live.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StackStart {
    sp: usize,
    argc: usize,
    argv: usize,
    envp: usize,
    auxv: usize,
}

impl StackStart {
    /// Final, aligned user SP. The word at this address is `argc`.
    pub fn sp(&self) -> usize {
        self.sp
    }

    #[cfg(paging)]
    pub fn argc(&self) -> usize {
        self.argc
    }

    #[cfg(paging)]
    pub fn argv(&self) -> usize {
        self.argv
    }

    #[cfg(paging)]
    pub fn envp(&self) -> usize {
        self.envp
    }

    #[cfg(paging)]
    pub fn auxv(&self) -> usize {
        self.auxv
    }
}

/// A checked layout borrowing the exact arguments that will be written.
pub(crate) struct StartupPlan<'a, S: ?Sized> {
    args: &'a StartupArguments<'a, S>,
    start: StackStart,
    top: usize,
    payload_start: usize,
    frame_end: usize,
}

impl<'a, S: StackString + ?Sized> StartupPlan<'a, S> {
    pub(crate) fn new(
        bottom: usize,
        top: usize,
        args: &'a StartupArguments<'a, S>,
    ) -> Result<Self, StackError> {
        let mut payload_start = top;
        for string in args
            .argv
            .iter()
            .chain(args.envp)
            .copied()
            .chain(args.execfn)
        {
            let bytes = string.bytes();
            if bytes.contains(&0) {
                return Err(StackError::InvalidArguments);
            }
            payload_start = bytes
                .len()
                .checked_add(1)
                .and_then(|len| payload_start.checked_sub(len))
                .filter(|start| *start >= bottom)
                .ok_or(StackError::TooSmall)?;
        }
        if let Some(random) = args.random {
            payload_start = payload_start
                .checked_sub(random.len())
                .filter(|start| *start >= bottom)
                .ok_or(StackError::TooSmall)?;
        }
        if args.auxv.iter().any(|entry| {
            entry.key == AT_NULL
                || (entry.key == AT_EXECFN && args.execfn.is_some())
                || (entry.key == AT_RANDOM && args.random.is_some())
        }) {
            return Err(StackError::InvalidArguments);
        }
        let payload_entries =
            usize::from(args.execfn.is_some()) + usize::from(args.random.is_some());
        // argc, the argv/envp NULL pointers and the terminating auxv pair.
        let frame_size = args
            .auxv
            .len()
            .checked_add(payload_entries)
            .and_then(|entries| entries.checked_mul(2))
            .and_then(|words| words.checked_add(args.argv.len()))
            .and_then(|words| words.checked_add(args.envp.len()))
            .and_then(|words| words.checked_add(5))
            .and_then(|words| words.checked_mul(WORD))
            .ok_or(StackError::TooSmall)?;
        let sp = payload_start
            .checked_sub(frame_size)
            .map(|sp| sp & !(STACK_ALIGNMENT - 1))
            .filter(|sp| *sp >= bottom)
            .ok_or(StackError::TooSmall)?;
        let argv = sp + WORD;
        let envp = argv + (args.argv.len() + 1) * WORD;
        let auxv = envp + (args.envp.len() + 1) * WORD;
        Ok(Self {
            args,
            start: StackStart {
                sp,
                argc: args.argv.len(),
                argv,
                envp,
                auxv,
            },
            top,
            payload_start,
            frame_end: sp + frame_size,
        })
    }

    pub(crate) fn sp(&self) -> usize {
        self.start.sp()
    }

    /// Number of bytes from the initial SP through the original stack top.
    pub(crate) fn len(&self) -> usize {
        self.top - self.sp()
    }

    pub(crate) fn frame_words(&self) -> usize {
        (self.frame_end - self.sp()) / WORD
    }

    /// Encode into the destination range prepared by the caller.
    pub(crate) fn write<E>(
        &self,
        mut write: impl FnMut(usize, &[u8]) -> Result<(), E>,
    ) -> Result<StackStart, E> {
        let mut payload = self.top;
        write(self.start.sp, &self.start.argc.to_ne_bytes())?;
        for (strings, mut slot) in [
            (self.args.argv, self.start.argv),
            (self.args.envp, self.start.envp),
        ] {
            for string in strings {
                push_string(&mut payload, string.bytes(), &mut write)?;
                write(slot, &payload.to_ne_bytes())?;
                slot += WORD;
            }
            write(slot, &0usize.to_ne_bytes())?;
        }

        let execfn = if let Some(name) = self.args.execfn {
            push_string(&mut payload, name.bytes(), &mut write)?;
            Some(AuxvEntry {
                key: AT_EXECFN,
                value: payload,
            })
        } else {
            None
        };
        let random = if let Some(bytes) = self.args.random {
            payload -= bytes.len();
            write(payload, bytes)?;
            Some(AuxvEntry {
                key: AT_RANDOM,
                value: payload,
            })
        } else {
            None
        };
        debug_assert_eq!(payload, self.payload_start);

        let mut slot = self.start.auxv;
        for entry in self
            .args
            .auxv
            .iter()
            .copied()
            .chain(execfn)
            .chain(random)
            .chain([AuxvEntry {
                key: AT_NULL,
                value: 0,
            }])
        {
            write(slot, &entry.key.to_ne_bytes())?;
            write(slot + WORD, &entry.value.to_ne_bytes())?;
            slot += 2 * WORD;
        }
        debug_assert_eq!(slot, self.frame_end);
        let padding = self.payload_start - self.frame_end;
        write(self.frame_end, &[0; STACK_ALIGNMENT][..padding])?;
        Ok(self.start)
    }
}

fn push_string<E>(
    top: &mut usize,
    bytes: &[u8],
    write: &mut impl FnMut(usize, &[u8]) -> Result<(), E>,
) -> Result<(), E> {
    *top -= bytes.len() + 1;
    write(*top, bytes)?;
    write(*top + bytes.len(), &[0])
}
