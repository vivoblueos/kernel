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

//! Physical frame ownership. Placement policies can store opaque metadata
//! on free pages without increasing the size of the per-page array.

use super::FrameDeallocationError;

/// An allocated frame can have at most 2^31 - 1 (2,147,483,647) references.
/// Zero is a plain free page. Bit 31 marks policy data, except for the
/// all-ones sentinel reserved for memory outside the allocatable pool.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(transparent)]
pub struct FrameState(u32);

const _: () = assert!(size_of::<FrameState>() == 4);

impl FrameState {
    const POLICY: u32 = 1 << 31;
    pub(super) const MAX_REFS: u32 = Self::POLICY - 1;
    pub const FREE: Self = Self(0);
    pub const RESERVED: Self = Self(u32::MAX);

    pub fn is_free(self) -> bool {
        self == Self::FREE || self.free_metadata().is_some()
    }

    pub(super) fn free_with_metadata(data: u32) -> Self {
        assert!(data < Self::POLICY - 1);
        Self(Self::POLICY | data)
    }

    pub(super) fn free_metadata(self) -> Option<u32> {
        (self != Self::RESERVED && self.0 & Self::POLICY != 0).then_some(self.0 & !Self::POLICY)
    }

    pub(super) fn allocated(references: u32) -> Self {
        assert!((1..=Self::MAX_REFS).contains(&references));
        Self(references)
    }

    pub fn references(self) -> Option<u32> {
        (1..=Self::MAX_REFS).contains(&self.0).then_some(self.0)
    }

    pub(super) fn retain(&mut self) -> Result<(), FrameDeallocationError> {
        let count = self
            .references()
            .ok_or(FrameDeallocationError::NotAllocated)?;
        if count == Self::MAX_REFS {
            return Err(FrameDeallocationError::InvalidRange);
        }
        self.0 += 1;
        Ok(())
    }

    pub(super) fn validate_release(self) -> Result<(), FrameDeallocationError> {
        if self == Self::RESERVED {
            return Err(FrameDeallocationError::Reserved);
        }
        if self.is_free() {
            return Err(FrameDeallocationError::NotAllocated);
        }
        Ok(())
    }

    /// Drop one validated reference. Return true only on the transition to free.
    pub(super) fn release(&mut self) -> bool {
        assert!(self.references().is_some());
        self.0 -= 1;
        *self == Self::FREE
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blueos_test_macro::test;

    #[test]
    fn free_metadata_is_opaque_to_frame_ownership() {
        for data in [0, 12345, FrameState::POLICY - 2] {
            let mut frame = FrameState::free_with_metadata(data);
            assert!(frame.is_free());
            assert_eq!(frame.references(), None);
            assert_eq!(frame.retain(), Err(FrameDeallocationError::NotAllocated));
            assert_eq!(
                frame.validate_release(),
                Err(FrameDeallocationError::NotAllocated)
            );
            assert_eq!(frame.free_metadata(), Some(data));
        }
        for frame in [
            FrameState::FREE,
            FrameState::RESERVED,
            FrameState::allocated(FrameState::MAX_REFS),
        ] {
            assert_eq!(frame.free_metadata(), None);
        }
    }
}
