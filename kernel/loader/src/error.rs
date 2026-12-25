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

//! Structured errors shared by positional reads and loading stages.

use crate::memory::{ProtectionLevel, TargetAddress};
use core::fmt::Debug;

pub type LoadResult<T> = core::result::Result<T, LoadError>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LoadStage {
    Beginning,
    Admit,
    Inspect,
    Plan,
    Allocate,
    Map,
    Decode,
    Relocate,
    Seal,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LoadErrorKind {
    BadElf,
    /// The target or the requested loading path cannot execute this image.
    Unsupported,
    /// A local relocation table format or record cannot be processed.
    UnsupportedRelocation,
    InvalidAlignment,
    IncorrectLayout,
    PermissionConflict,
    OutOfBounds,
    IntegerOverflow,
    ResourceLimit,
    OutOfMemory,
    Backend,
    Io,
}

#[derive(Debug, Eq, PartialEq)]
pub enum HeaderField {
    Magic,
    Class,
    Endian,
    Version,
    Type,
    Machine,
    Flags,
    Entry,
    HeaderSize,
    ProgramHeaderSize,
    ProgramHeaderCount,
    ProgramHeaderTable,
}

#[derive(Debug)]
pub enum ProgramHeaderField {
    Type,
    FileRange,
    VirtualRange,
    Align,
    Permissions,
    DuplicateDynamic,
    DuplicatePhdr,
    DuplicateRelro,
    DuplicateStack,
    UnsupportedInterpreter,
    UnsupportedTls,
    ExecutableStack,
}

#[derive(Debug)]
pub enum LimitKind {
    FileLength,
    ProgramHeaderCount,
    LoadSegmentCount,
    ImageSpan,
    SegmentAlignment,
    DynamicEntryCount,
    RelocationCount,
    LifecycleEntryCount,
}

#[non_exhaustive]
#[derive(Debug)]
pub enum ErrorContext {
    None,
    FileRange {
        offset: u64,
        len: u64,
        file_len: u64,
    },
    TargetRange {
        start: TargetAddress,
        len: u64,
        align: u64,
    },
    TargetBounds {
        start: TargetAddress,
        end: TargetAddress,
    },
    Allocation {
        base: TargetAddress,
        len: u64,
        align: u64,
    },
    MemoryAccess {
        allocation_base: TargetAddress,
        allocation_len: u64,
        allocation_align: u64,
        offset: u64,
        len: u64,
    },
    DynamicTag {
        tag: u64,
        value: u64,
    },
    Relocation {
        target: TargetAddress,
        raw_type: u32,
        symbol_index: u32,
    },
    Protection {
        required: ProtectionLevel,
        provided: ProtectionLevel,
    },
    HeaderField {
        field: HeaderField,
        value: u64,
    },
    ProgramHeader {
        index: u16,
        field: ProgramHeaderField,
        value: u64,
    },
    Limit {
        resource: LimitKind,
        actual: u64,
        maximum: u64,
    },
}

pub struct LoadError {
    stage: Option<LoadStage>,
    kind: LoadErrorKind,
    context: ErrorContext,
}

impl LoadError {
    /// Identify a relocation record independently of its source table format.
    pub(crate) fn relocation(
        target: TargetAddress,
        raw_type: u32,
        symbol_index: u32,
        kind: LoadErrorKind,
    ) -> Self {
        Self::new(
            kind,
            ErrorContext::Relocation {
                target,
                raw_type,
                symbol_index,
            },
        )
    }

    /// Describe a program-header failure without coupling loading stages.
    pub(crate) fn program_header(
        index: u16,
        field: ProgramHeaderField,
        value: u64,
        kind: LoadErrorKind,
    ) -> LoadError {
        LoadError::new(
            kind,
            ErrorContext::ProgramHeader {
                index,
                field,
                value,
            },
        )
    }

    #[inline]
    pub const fn new(kind: LoadErrorKind, context: ErrorContext) -> Self {
        Self {
            stage: None,
            kind,
            context,
        }
    }

    /// Keep the first stage attached while the error crosses outer layers.
    #[inline]
    pub const fn at_stage(mut self, stage: LoadStage) -> Self {
        if self.stage.is_none() {
            self.stage = Some(stage)
        }
        self
    }

    /// Attach an error context, keeping any context the error already has.
    #[inline]
    pub fn with_context(mut self, context: ErrorContext) -> Self {
        if matches!(self.context, ErrorContext::None) {
            self.context = context;
        }
        self
    }

    #[inline]
    pub const fn stage(&self) -> Option<LoadStage> {
        self.stage
    }

    #[inline]
    pub const fn kind(&self) -> LoadErrorKind {
        self.kind
    }

    #[inline]
    pub const fn context(&self) -> &ErrorContext {
        &self.context
    }
}

impl Debug for LoadError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let mut debug = f.debug_struct("LoadError");

        match self.stage {
            Some(stage) => {
                debug.field("stage", &stage);
            }
            None => {
                debug.field("stage", &"<stage not attached>");
            }
        }

        debug
            .field("kind", &self.kind)
            .field("context", &self.context)
            .finish()
    }
}
