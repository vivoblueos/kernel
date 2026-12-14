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

//! Sv39 page-table format for RISC-V64.
//!
//! This is the architecture half of the generic mapper in [`crate::mm::paging`]:
//! it turns `(physical address, MemAttribute)` into an Sv39 leaf PTE and back,
//! and tells the generic walker how to index the three levels. It builds no
//! tables and installs nothing; [`crate::arch::riscv::mmu`] owns the Sv39
//! builder used by user address spaces, and this type is what makes the shared
//! `PageMapper`/`PageFormat` machinery compile and behave on RV64.
//!
//! Sv39 geometry: 4 KiB granule, three levels of 9 bits, 39-bit virtual
//! addresses. Level 0 is the root (VPN[2], bits [38:30]); the leaf level is 2
//! (VPN[0], bits [20:12]), matching the generic walker's convention that level
//! `LEVELS - 1` holds the leaf.
//!
//! `MODE = Sv39` must already be selected through `satp`; these descriptors say
//! nothing about the mode on their own.

use crate::mm::{paging::PageFormat, MemAttribute, MemFlags, MemType};

const PAGE_SIZE: usize = 4096;
const LEVELS: u8 = 3;
/// Sv39 names 39-bit virtual addresses.
const VIRT_ADDR_BITS: u8 = 39;
/// Sv39 PPNs are 44 bits, so physical addresses are `12 + 44 = 56` bits wide.
const PHYS_ADDR_BITS: u8 = 56;
/// The low window of the 39-bit space: `[0, 1 << 38)`.
///
/// Bit 38 selects the half here, so `1 << VIRT_ADDR_BITS` is not a usable upper
/// bound. Only addresses below `1 << 38` are canonical with bits [63:39] clear;
/// `[1 << 38, 1 << 39)` has bit 38 set and zeros above it, which is a
/// non-canonical encoding — the hardware faults on it, while the index bits
/// [38:12] are identical to a low address, so a walker that accepted it would
/// alias the low window.
const VA_WINDOW_BITS: u8 = 38;

const PTE_V: usize = 1 << 0;
const PTE_R: usize = 1 << 1;
const PTE_W: usize = 1 << 2;
const PTE_X: usize = 1 << 3;
const PTE_U: usize = 1 << 4;
const PTE_G: usize = 1 << 5;
const PTE_A: usize = 1 << 6;
const PTE_D: usize = 1 << 7;

const PTE_PPN_SHIFT: usize = 10;
const PTE_PPN_BITS: usize = 44;
/// PPN occupies bits [53:10]; everything below is flags.
const PTE_PPN_MASK: usize = ((1usize << PTE_PPN_BITS) - 1) << PTE_PPN_SHIFT;

/// Encode `phys` into the PPN field of a PTE.
const fn ppn_field(phys: usize) -> usize {
    ((phys >> 12) << PTE_PPN_SHIFT) & PTE_PPN_MASK
}

/// Decode the physical address named by a PTE.
const fn pte_phys(entry: usize) -> usize {
    ((entry & PTE_PPN_MASK) >> PTE_PPN_SHIFT) << 12
}

/// An Sv39 page-table entry.
pub struct PageEntry;

impl PageFormat for PageEntry {
    const PAGE_SIZE: usize = PAGE_SIZE;
    const LEVELS: u8 = LEVELS;
    const VIRT_ADDR_BITS: u8 = VIRT_ADDR_BITS;
    const PHYS_ADDR_BITS: u8 = PHYS_ADDR_BITS;
    const VA_WINDOW_BITS: u8 = VA_WINDOW_BITS;

    /// A non-leaf entry: `V = 1` with `R = W = X = 0` points at the next table.
    fn table_descriptor(base: usize) -> usize {
        ppn_field(base) | PTE_V
    }

    /// Decode either a next-level table pointer or a 4 KiB leaf.
    ///
    /// Sv39 has no descriptor-type bit the way AArch64 does: a valid entry is
    /// a table when `R/W/X` are all clear and a leaf otherwise. Both carry their
    /// physical frame in the PPN field, so the generic walker can use one
    /// decoder for both. Superpage leaves (which this format never emits) would
    /// also decode here; the shared mapper only ever creates 4 KiB leaves.
    fn table_address(entry: usize) -> Option<usize> {
        (entry & PTE_V != 0).then(|| pte_phys(entry))
    }

    fn is_valid(entry: usize) -> bool {
        entry & PTE_V != 0
    }

    /// Sv39 names no descriptor kind, so the permission bits decide: an entry
    /// with `R`, `W` or `X` set maps memory (4 KiB leaf, or a megapage/gigapage
    /// leaf planted by `arch::riscv::mmu`), and one with all three clear points
    /// at the next level.
    ///
    /// This matters for more than tidiness: the shared walker frees intermediate
    /// tables by recursing into every non-leaf entry. Without this predicate a
    /// 2 MiB data page at level 1 would be walked as a page table, and every
    /// non-zero word inside the user's data would be freed as a child table.
    fn is_leaf(entry: usize) -> bool {
        entry & PTE_V != 0 && entry & (PTE_R | PTE_W | PTE_X) != 0
    }

    fn get_translate(base: usize, att: MemAttribute, _is_block: bool) -> usize {
        let flags = att.flags;
        // No access requested: leave the slot empty rather than emitting a
        // leaf that could never be used.
        if !flags.intersects(MemFlags::READ | MemFlags::WRITE | MemFlags::EXECUTE) {
            return 0;
        }
        // Sv39 reserves `W = 1, R = 0`, so a writable or executable mapping
        // must also be readable.
        assert!(
            flags.contains(MemFlags::READ),
            "Sv39 mappings require READ for WRITE or EXECUTE"
        );
        // Device memory is never executable; reject it here so a bad attribute
        // combination cannot produce an `X` PTE over MMIO.
        if matches!(att.memory_type, MemType::Device) {
            assert!(
                !flags.contains(MemFlags::EXECUTE),
                "device memory cannot be executable"
            );
        }

        // A and D are set eagerly: the trap handler does not yet emulate the
        // hardware A/D update, and a leaf left with them clear would fault on
        // the first access.
        let mut entry = PTE_V | PTE_A | PTE_D;
        if flags.contains(MemFlags::READ) {
            entry |= PTE_R;
        }
        if flags.contains(MemFlags::WRITE) {
            entry |= PTE_W;
        }
        if flags.contains(MemFlags::EXECUTE) {
            entry |= PTE_X;
        }
        if flags.contains(MemFlags::USER) {
            entry |= PTE_U;
        }
        if flags.contains(MemFlags::GLOBAL) {
            entry |= PTE_G;
        }
        // Sv39 has no cache-policy encoding for the M-mode kernel's use here
        // (PBMT is an extension, and the kernel never translates its own
        // accesses). `att.memory_type` only decides the executable check above.
        ppn_field(base) | entry
    }

    /// Sv39 U-mode lives in the low half only; the high half needs bits [63:39]
    /// all ones *and* bit 38 set, which this port never maps.
    fn valid_va(addr: usize) -> bool {
        addr < (1usize << VA_WINDOW_BITS)
    }

    fn entry_flags(entry: usize) -> MemFlags {
        let mut flags = MemFlags::empty();
        if entry & PTE_R != 0 {
            flags |= MemFlags::READ;
        }
        if entry & PTE_W != 0 {
            flags |= MemFlags::WRITE;
        }
        if entry & PTE_X != 0 {
            flags |= MemFlags::EXECUTE;
        }
        if entry & PTE_U != 0 {
            flags |= MemFlags::USER;
        }
        if entry & PTE_G != 0 {
            flags |= MemFlags::GLOBAL;
        }
        flags
    }

    fn get_index(base: usize, level: u8) -> usize {
        assert!(level < LEVELS, "Invalid page table level");
        // Level 0 is the root, so the top 9 bits of the 39-bit address.
        let shift = 12 + 9 * (LEVELS - 1 - level);
        (base >> shift) & 0x1ff
    }
}

// `mod page` only exists on RV64, so the suite has to run in the RV64 test
// image to run at all. It is integer-only: `MemAttribute` in, PTE out, no
// translator and no frames. `#[test]` is the harness attribute from
// `blueos_test_macro`, not the builtin one, which would drag libtest and std
// into this `#![no_std]` crate.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::mm::{CachePolicy, MemFlags, MemType};
    use blueos_test_macro::test;

    fn att(flags: MemFlags) -> MemAttribute {
        MemAttribute {
            flags,
            memory_type: MemType::Normal(CachePolicy::WriteBack),
        }
    }

    #[test]
    fn geometry_matches_sv39() {
        assert_eq!(PageEntry::PAGE_SIZE, 4096);
        assert_eq!(PageEntry::LEVELS, 3);
        assert_eq!(PageEntry::VIRT_ADDR_BITS, 39);
        assert_eq!(PageEntry::PHYS_ADDR_BITS, 56);
    }

    #[test]
    fn level_indices_take_nine_bits_from_the_top_down() {
        let va = (0b1_0101_0101 << 30) | (0b0_1010_1010 << 21) | (0b1_1000_0011 << 12) | 0xabc;
        assert_eq!(PageEntry::get_index(va, 0), 0b1_0101_0101);
        assert_eq!(PageEntry::get_index(va, 1), 0b0_1010_1010);
        assert_eq!(PageEntry::get_index(va, 2), 0b1_1000_0011);
    }

    #[test]
    fn user_leaf_encodes_rwx_and_the_u_bit() {
        let base = 0x8000_0000;
        let e = PageEntry::get_translate(
            base,
            att(MemFlags::READ
                | MemFlags::WRITE
                | MemFlags::EXECUTE
                | MemFlags::USER
                | MemFlags::GLOBAL),
            false,
        );
        assert_ne!(e & PTE_V, 0, "leaf must be valid");
        assert_ne!(e & PTE_A, 0, "A must be preset");
        assert_ne!(e & PTE_D, 0, "D must be preset");
        assert_ne!(e & PTE_R, 0);
        assert_ne!(e & PTE_W, 0);
        assert_ne!(e & PTE_X, 0);
        assert_ne!(e & PTE_U, 0);
        assert_ne!(e & PTE_G, 0, "GLOBAL must set the G bit");
        assert_eq!(pte_phys(e), base);
        assert_eq!(PageEntry::table_address(e), Some(base));
        assert!(PageEntry::is_leaf(e), "a permissioned entry maps memory");
    }

    #[test]
    fn no_access_flags_produce_an_empty_slot() {
        assert_eq!(
            PageEntry::get_translate(0x8000_0000, att(MemFlags::USER), false),
            0
        );
    }

    #[test]
    fn table_descriptor_round_trips_and_is_not_a_leaf() {
        let base = 0x8000_1000;
        let d = PageEntry::table_descriptor(base);
        assert!(PageEntry::is_valid(d));
        assert_eq!(d & (PTE_R | PTE_W | PTE_X), 0, "R/W/X clear means table");
        assert!(!PageEntry::is_leaf(d), "a next-level table is not a leaf");
        assert_eq!(PageEntry::table_address(d), Some(base));
    }

    #[test]
    fn a_megapage_leaf_is_a_leaf_not_a_table() {
        // What `arch::riscv::mmu` plants at level 1: a 2 MiB leaf whose PPN
        // names the *data* frame.
        let entry = (0x8040_0000usize >> 12) << PTE_PPN_SHIFT | PTE_V | PTE_R | PTE_W | PTE_X;
        assert!(PageEntry::is_leaf(entry));
        // The frame field still decodes, which is why the walker cannot use
        // `table_address` alone to decide whether descending is safe.
        assert_eq!(PageEntry::table_address(entry), Some(0x8040_0000));
    }

    #[test]
    fn invalid_entry_decodes_to_none() {
        assert!(!PageEntry::is_valid(0));
        assert_eq!(PageEntry::table_address(0), None);
    }

    #[test]
    fn only_the_low_window_is_mappable() {
        assert!(PageEntry::valid_va(0));
        assert!(PageEntry::valid_va(PAGE_SIZE));
        assert!(PageEntry::valid_va((1usize << VA_WINDOW_BITS) - PAGE_SIZE));
        // Inside the encoded 39-bit space, outside the window: bit 38 set with
        // bits [63:39] clear is non-canonical for the hardware.
        assert!(!PageEntry::valid_va(1usize << VA_WINDOW_BITS));
        assert!(!PageEntry::valid_va(1usize << VIRT_ADDR_BITS));
        // The high half needs a sign extension this port never maps.
        assert!(!PageEntry::valid_va(0xffff_ff80_0000_1000));
    }
}
