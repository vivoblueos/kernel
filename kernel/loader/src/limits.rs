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

//! Caller-supplied resource bounds checked before allocating or reading ELF tables.

use crate::{
    error::{ErrorContext, LimitKind, LoadErrorKind},
    LoadError, LoadResult,
};

/// Per-image resource bounds; these limits do not preallocate image backing.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LoadLimits {
    max_file_len: u64,
    max_program_headers: u16,
    max_load_segments: u16,
    max_image_span: u64,
    max_segment_alignment: u64,
    // Includes the terminating DT_NULL; storage grows only for preceding entries.
    max_dynamic_entries: u64,
    // Counts unique records after normalizing overlapping main/PLT tables.
    max_relocations: u64,
    // Counts declared array slots (including sentinels) and direct init/fini calls.
    max_lifecycle_entries: u64,
}

impl LoadLimits {
    /// Bound the work and memory needed to load the image. Debug sections
    /// and other bytes outside the loaded segments can make the file larger.
    pub const DEFAULT: Self = Self::new(
        u64::MAX,
        128,
        32,
        64 * 1024 * 1024,
        1024 * 1024 * 1024,
        1024,
        64 * 1024,
        1024,
    );

    #[inline]
    pub const fn new(
        max_file_len: u64,
        max_program_headers: u16,
        max_load_segments: u16,
        max_image_span: u64,
        max_segment_alignment: u64,
        max_dynamic_entries: u64,
        max_relocations: u64,
        max_lifecycle_entries: u64,
    ) -> Self {
        Self {
            max_file_len,
            max_program_headers,
            max_load_segments,
            max_image_span,
            max_segment_alignment,
            max_dynamic_entries,
            max_relocations,
            max_lifecycle_entries,
        }
    }

    /// Opt into a separate limit on the complete input file.
    #[inline]
    pub const fn with_max_file_len(mut self, maximum: u64) -> Self {
        self.max_file_len = maximum;
        self
    }

    #[inline]
    pub const fn with_max_program_headers(mut self, maximum: u16) -> Self {
        self.max_program_headers = maximum;
        self
    }

    #[inline]
    pub const fn with_max_load_segments(mut self, maximum: u16) -> Self {
        self.max_load_segments = maximum;
        self
    }

    #[inline]
    pub const fn with_max_image_span(mut self, maximum: u64) -> Self {
        self.max_image_span = maximum;
        self
    }

    #[inline]
    pub const fn with_max_segment_alignment(mut self, maximum: u64) -> Self {
        self.max_segment_alignment = maximum;
        self
    }

    #[inline]
    pub const fn with_max_dynamic_entries(mut self, maximum: u64) -> Self {
        self.max_dynamic_entries = maximum;
        self
    }

    #[inline]
    pub const fn with_max_relocations(mut self, maximum: u64) -> Self {
        self.max_relocations = maximum;
        self
    }

    #[inline]
    pub const fn with_max_lifecycle_entries(mut self, maximum: u64) -> Self {
        self.max_lifecycle_entries = maximum;
        self
    }

    pub fn check_lifecycle_entry_count(&self, actual: u64) -> LoadResult<()> {
        check_limit(
            LimitKind::LifecycleEntryCount,
            actual,
            self.max_lifecycle_entries,
        )
    }

    /// Limit a read to the remaining budget before looking for DT_NULL.
    pub(crate) fn remaining_dynamic_entries(&self, consumed: u64) -> LoadResult<u64> {
        check_limit(
            LimitKind::DynamicEntryCount,
            consumed.saturating_add(1),
            self.max_dynamic_entries,
        )?;
        Ok(self.max_dynamic_entries - consumed)
    }

    pub fn check_relocation_count(&self, actual: u64) -> LoadResult<()> {
        check_limit(LimitKind::RelocationCount, actual, self.max_relocations)
    }

    pub fn check_file_len(&self, actual: u64) -> LoadResult<()> {
        check_limit(LimitKind::FileLength, actual, self.max_file_len)
    }

    pub fn check_program_header_count(&self, actual: u16) -> LoadResult<()> {
        check_limit(
            LimitKind::ProgramHeaderCount,
            u64::from(actual),
            u64::from(self.max_program_headers),
        )
    }

    pub fn check_load_segment_count(&self, actual: usize) -> LoadResult<()> {
        check_limit(
            LimitKind::LoadSegmentCount,
            actual as u64,
            u64::from(self.max_load_segments),
        )
    }

    pub fn check_image_span(&self, actual: u64) -> LoadResult<()> {
        check_limit(LimitKind::ImageSpan, actual, self.max_image_span)
    }

    pub fn check_segment_alignment(&self, actual: u64) -> LoadResult<()> {
        check_limit(
            LimitKind::SegmentAlignment,
            actual,
            self.max_segment_alignment,
        )
    }
}

impl Default for LoadLimits {
    fn default() -> Self {
        Self::DEFAULT
    }
}

fn check_limit(resource: LimitKind, actual: u64, maximum: u64) -> LoadResult<()> {
    if actual <= maximum {
        return Ok(());
    }
    Err(LoadError::new(
        LoadErrorKind::ResourceLimit,
        ErrorContext::Limit {
            resource,
            actual,
            maximum,
        },
    ))
}
