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

//! First-fit placement for physical frame runs.

use super::{FrameAlgorithm, FrameState};

pub struct FirstFit {
    base_pfn: usize,
    // No free frame exists below this index.
    first_free: usize,
}

impl FrameAlgorithm for FirstFit {
    fn new(base_pfn: usize, states: &[FrameState]) -> Self {
        Self {
            base_pfn,
            first_free: states
                .iter()
                .position(|s| s.is_free())
                .unwrap_or(states.len()),
        }
    }

    unsafe fn allocate(
        &mut self,
        states: &mut [FrameState],
        count: usize,
        align_pages: usize,
    ) -> Option<usize> {
        let mut run = 0;
        for index in self.first_free..states.len() {
            if !states[index].is_free() {
                run = 0;
                continue;
            }
            if run == 0 && (self.base_pfn + index) & (align_pages - 1) != 0 {
                continue;
            }
            run += 1;
            if run == count {
                let end = index + 1;
                let first = end - count;
                // Preserve shorter or unaligned runs skipped by this search.
                if first == self.first_free {
                    self.first_free = states[end..]
                        .iter()
                        .position(|s| s.is_free())
                        .map_or(states.len(), |offset| end + offset);
                }
                return Some(first);
            }
        }
        None
    }

    unsafe fn release(&mut self, _: &mut [FrameState], index: usize) {
        self.first_free = self.first_free.min(index);
    }
}
