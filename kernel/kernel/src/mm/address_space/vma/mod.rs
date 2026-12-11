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

use crate::{error, mm::MemFlags};

#[cfg(paging)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum MemoryBackend {
    Reserved,
    Anonymous,
    Image(alloc::sync::Arc<crate::mm::image_allocator::ImageBacking>),
    #[cfg(enable_vfs)]
    File {
        source: alloc::sync::Arc<crate::vfs::MappedFile>,
        offset: usize,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vma {
    start: usize,
    end: usize,
    flags: MemFlags,
    #[cfg(paging)]
    pub(crate) backend: MemoryBackend,
}

impl Vma {
    pub const fn new(start: usize, end: usize, flags: MemFlags) -> Result<Self, error::Error> {
        if start >= end {
            return Err(error::code::EINVAL);
        }
        Ok(Self {
            start,
            end,
            flags,
            #[cfg(paging)]
            backend: MemoryBackend::Reserved,
        })
    }

    fn map() -> Result<(), error::Error> {
        todo!()
    }

    fn unmap() -> Result<(), error::Error> {
        todo!()
    }

    pub fn start(&self) -> usize {
        self.start
    }

    pub fn end(&self) -> usize {
        self.end
    }

    pub fn flags(&self) -> MemFlags {
        self.flags
    }

    pub fn len(&self) -> usize {
        self.end - self.start
    }

    pub fn is_empty(&self) -> bool {
        self.end == self.start
    }

    /// `true` when `addr` lies in `[start, end)`.
    pub fn contains(&self, addr: usize) -> bool {
        self.start <= addr && addr < self.end
    }

    pub(crate) fn set_end(&mut self, new_end: usize) -> Result<(), error::Error> {
        if new_end <= self.start {
            return Err(error::code::EINVAL);
        }
        self.end = new_end;
        Ok(())
    }

    /// Change `start`. Because `start` is the BTreeMap key, the caller **must**
    /// remove the node from the tree and re-insert it under the new key after
    /// this call (see the [`super::AddressSpace`] invariant). Re-validates
    /// `start < end`.
    pub(crate) fn set_start(&mut self, new_start: usize) -> Result<(), error::Error> {
        if new_start >= self.end {
            return Err(error::code::EINVAL);
        }
        self.start = new_start;
        Ok(())
    }

    pub(crate) fn set_flags(&mut self, flags: MemFlags) {
        self.flags = flags;
    }
}
