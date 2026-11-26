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

mod a64_4k;

use crate::mm::paging::PageFormat;

#[cfg(aarch64_va_bits_39)]
pub type PageEntry = a64_4k::PageEntry<3>;

#[cfg(aarch64_va_bits_48)]
pub type PageEntry = a64_4k::PageEntry<4>;

/// Highest user virtual address (inclusive) in the configured TTBR0_EL1 range.
pub const MAX_USERSPACE_VADDR: usize = (1usize << PageEntry::VIRT_ADDR_BITS) - 1;
