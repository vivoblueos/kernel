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

//! Image memory preparation and owning mappings.
//!
//! Submit one complete `ImageLayout` to `ImageAllocator::prepare_image`. The
//! returned `ImageMapping` owns its backing or the exclusive use of borrowed
//! storage. Moving it retains that storage; dropping it releases the resources.
//! Mappings begin with loader read/write access. Each PT_LOAD is handed to the
//! backend through `ImageMapping::initialize_segment`; a backend that copies
//! bytes does so through `write` and `zero`, and a demand-paged backend may
//! retain the file extent instead. Segment permissions are then applied
//! through `ImageMapping::set_permissions`. After relocation, synchronize
//! executable ranges through `CodeCache` and remove RELRO writes.

pub(crate) mod address;
mod layout;

use crate::LoadResult;

pub use address::{TargetAddress, TargetRange};
pub use layout::{AllocationOffset, ImageLayout, MemoryPermissions, Placement, SegmentLayout};

/// Required and provided enforcement levels shared with memory backends.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ProtectionLevel {
    /// Permissions are metadata; CPU accesses are not restricted by this backend.
    #[default]
    LogicalOnly,
    /// Permissions are enforced for the image's execution context.
    HardwareEnforced,
}

/// Prepares image storage and transfers its lifetime to the returned mapping.
///
/// The allocation type is backend-specific: it may own heap storage, page
/// mappings, or an exclusive claim on a fixed region. It must retain everything
/// needed for access and cleanup independently of this factory's lifetime.
pub trait ImageAllocator {
    type Allocation: ImageMapping;

    /// Prepare the complete logical reservation and every listed segment.
    ///
    /// All offsets share one target execution base. Physical backing may be
    /// scattered and gaps need not be backed. On success, EVERY listed segment
    /// must immediately support `ImageMapping::initialize_segment`, `read`,
    /// `write` and `zero`, regardless of its eventual `SegmentLayout::permissions()`.
    /// A backend that fills the segment itself needs this initial read/write
    /// access to copy file contents and clear BSS, including for segments that
    /// will become read-only or executable. It lasts until the loader changes
    /// the range through `ImageMapping::set_permissions`.
    ///
    /// A backend must either provide the actual readable/writable mapping or
    /// initialization access required by those operations, or override
    /// `initialize_segment` to supply each segment's bytes itself; recording
    /// R/W flags alone is insufficient. Use the layout's eventual permissions
    /// to prepare suitable backing, including execution support where requested.
    /// Successful reads must never expose uninitialized bytes.
    ///
    /// Borrowed storage must be exclusively available for this mapping. Its
    /// previous contents need not be preserved, even when preparation fails.
    /// Prepare it for a fresh load before returning success; a caller must not
    /// overwrite a live image or rely on bytes left by a previous attempt.
    ///
    /// On error, release any resources acquired by this call. On success, the
    /// returned allocation is solely responsible for cleanup through `Drop`.
    fn prepare_image(&mut self, layout: &ImageLayout) -> LoadResult<Self::Allocation>;
}

/// An owning image allocation with backend-mediated byte access.
///
/// The base is a target execution VA, not necessarily a host pointer. Every
/// access must check overflow, allocation bounds and the backing required for
/// that access. An empty access at the end is permitted; an offset beyond the
/// end is not. Failed writes or zeroing may have partially changed contents.
///
/// Implementations must retain all backing and exclusive-use claims while
/// alive. `Drop` releases owned resources or ends the borrow, without allocating,
/// failing or panicking. It does not restore previous contents or distinguish
/// loading failure from normal unload. The image owner must ensure execution
/// and other users have ended before dropping a published mapping.
///
/// Resource-owning implementations should carry type-level `#[must_use]`.
/// Reads require current READ permission; writes and zeroing require WRITE.
/// Check those current permissions throughout the mapping's lifetime, including
/// its initial R/W state. Empty accesses require no permission bits.
pub trait ImageMapping {
    fn base(&self) -> TargetAddress;
    fn len(&self) -> u64;
    fn align(&self) -> u64;

    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn read(&self, offset: AllocationOffset, dst: &mut [u8]) -> LoadResult<()>;
    fn write(&mut self, offset: AllocationOffset, data: &[u8]) -> LoadResult<()>;
    fn zero(&mut self, offset: AllocationOffset, len: u64) -> LoadResult<()>;

    /// Initialize a validated PT_LOAD from this image's reader. A demand-paged
    /// backend may retain the file extent and supply its zero tail on fault.
    fn initialize_segment(
        &mut self,
        reader: &dyn crate::ElfReader,
        offset: AllocationOffset,
        file_offset: u64,
        file_len: u64,
        memory_len: u64,
    ) -> LoadResult<()> {
        let bss = memory_len.checked_sub(file_len).ok_or_else(|| {
            crate::LoadError::new(
                crate::error::LoadErrorKind::BadElf,
                crate::error::ErrorContext::None,
            )
        })?;
        let mut scratch = [0; 512];
        let mut copied = 0;
        while copied < file_len {
            let len = (file_len - copied).min(scratch.len() as u64) as usize;
            let pos = file_offset.checked_add(copied).ok_or_else(|| {
                crate::LoadError::new(
                    crate::error::LoadErrorKind::IntegerOverflow,
                    crate::error::ErrorContext::None,
                )
            })?;
            reader.read_exact_at(pos, &mut scratch[..len])?;
            self.write(offset.checked_add(copied)?, &scratch[..len])?;
            copied += len as u64;
        }
        if bss != 0 {
            self.zero(offset.checked_add(file_len)?, bss)?;
        }
        Ok(())
    }

    /// Enforcement guaranteed by a successful `set_permissions` call.
    /// The reported level must remain valid for this mapping's lifetime.
    fn protection_level(&self) -> ProtectionLevel;

    /// Replace permissions on [offset, offset + len), retaining all other ranges.
    /// The requested mask replaces the current bits and may add or remove rights.
    ///
    /// An empty range within the allocation, including its end, is a no-op.
    /// Validate overflow, allocation bounds, page/MPU granularity and aliases
    /// before changing permissions. Reject unsupported boundary-page conflicts;
    /// do not alter permissions outside the range to satisfy a request.
    /// NONE may also revoke an unbacked hole, without allocating backing.
    /// Complete required translation invalidation and architecture barriers
    /// before returning success. The loader applies ordinary segment permissions
    /// after initialization, then synchronizes code and closes RELRO later;
    /// permitting EXECUTE does not authorize execution before cache publication.
    ///
    /// Failure may leave partially changed permissions. Drop must still release
    /// the mapping safely; a borrowed workspace must be prepared afresh before
    /// another load. LogicalOnly must not be reported as hardware enforcement.
    fn set_permissions(
        &mut self,
        offset: AllocationOffset,
        len: u64,
        permissions: MemoryPermissions,
    ) -> LoadResult<()>;
}

impl<M: ImageAllocator + ?Sized> ImageAllocator for &mut M {
    type Allocation = M::Allocation;

    fn prepare_image(&mut self, layout: &ImageLayout) -> LoadResult<Self::Allocation> {
        (**self).prepare_image(layout)
    }
}
