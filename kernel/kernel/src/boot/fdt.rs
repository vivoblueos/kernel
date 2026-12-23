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

//! Decode the bootloader's memory layout before allocating any frames.

use crate::{
    arch::page::PageEntry,
    boards,
    mm::{
        kernel_phys_to_virt, kernel_virt_to_phys,
        memory_bank::{MemoryBank, MemoryRegion},
        paging::PageFormat,
        CachePolicy, MemFlags, MemType, PhysicalAddress, VirtualAddress,
    },
};
use core::ops::Range;
use flat_device_tree::Fdt;
use heapless::Vec;
use spin::Once;

const PAGE: usize = PageEntry::PAGE_SIZE;
type Span = Range<usize>;
// Allow additional holes for firmware, the DTB and the initrd before heap setup.
const MAX_BANKS: usize = 48;
type Banks = Vec<MemoryBank, MAX_BANKS>;
type Reservations = Vec<Span, MAX_BANKS>;
static INFO: Once<BootInfo> = Once::new();

pub(super) struct BootInfo {
    pub fdt: Fdt<'static>,
    pub banks: Banks,
    dtb: Span,
    pub initrd: Option<Span>,
}

fn overlaps(a: &Span, b: &Span) -> bool {
    a.start < b.end && b.start < a.end
}

fn contains(outer: &Span, inner: &Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

fn pages(span: &Span) -> Span {
    span.start & !(PAGE - 1)
        ..span
            .end
            .checked_next_multiple_of(PAGE)
            .expect("boot range overflow")
}

fn span(start: usize, size: usize) -> Span {
    start..start.checked_add(size).expect("physical range overflow")
}

fn initrd_range(start: Option<usize>, end: Option<usize>) -> Result<Option<Span>, &'static str> {
    match (start, end) {
        (None, None) => Ok(None),
        (Some(start), Some(end)) if start < end => Ok(Some(start..end)),
        _ => Err("invalid /chosen initrd bounds"),
    }
}

fn initrd(fdt: &Fdt) -> Option<Span> {
    // Walk root children for all boot nodes. Unlike find_node, this skips
    // FDT_NOP tokens between siblings left by bootloader fixups.
    let chosen = fdt.find_all_nodes("/chosen").next()?;
    let addr = |name| {
        chosen
            .property(name)
            .map(|p| p.as_usize().expect("invalid initrd address"))
    };
    initrd_range(addr("linux,initrd-start"), addr("linux,initrd-end")).expect("invalid initrd")
}

// The early page tables and frame metadata cover the board's physical aperture.
// A DTB may narrow that aperture or split it into several banks, never extend it.
fn aperture() -> Span {
    span(
        boards::PHYS_DRAM_BASE as usize,
        boards::PHYS_DRAM_SIZE as usize,
    )
}

fn kernel_image() -> Span {
    let end = kernel_virt_to_phys(VirtualAddress::new((&raw const super::_end).addr()));
    blueos_kconfig::CONFIG_KERNEL_PHYS_BASE as usize..end.into_raw()
}

/// # Safety
/// The bootloader must supply a readable DTB that stays immutable for the
/// lifetime of the kernel. Its pages must be reserved before frame allocation.
unsafe fn read_dtb(addr: PhysicalAddress) -> Fdt<'static> {
    let start = addr.into_raw();
    let validate = |size| {
        let range = span(start, size);
        assert!(
            contains(&aperture(), &range) && !overlaps(&kernel_image(), &range),
            "boot DTB outside available RAM"
        );
    };
    validate(8);
    let ptr = kernel_phys_to_virt(addr).into_raw() as *const u8;
    // SAFETY: The arm64 boot contract supplies a readable DTB. Check the
    // header separately before trusting totalsize to construct the slice.
    let size = u32::from_be(unsafe { ptr.add(4).cast::<u32>().read_unaligned() }) as usize;
    assert!((40..=2 * 1024 * 1024).contains(&size), "invalid DTB size");
    validate(size);
    // SAFETY: The blob fits the bootstrap direct map. Its pages are kept
    // mapped and excluded from allocation before any frames are used.
    let bytes = unsafe { core::slice::from_raw_parts(ptr, size) };
    Fdt::new(bytes).expect("invalid boot DTB")
}

pub(super) fn get() -> Option<&'static BootInfo> {
    let addr = super::boot_dtb()?;
    Some(INFO.call_once(|| {
        // SAFETY: The primary saved the arm64 boot argument. We exclude the
        // entire DTB from allocatable memory before initializing the allocator.
        let fdt = unsafe { read_dtb(addr) };
        let dtb = span(addr.into_raw(), fdt.total_size());
        let initrd = initrd(&fdt);
        let banks = memory_banks(&fdt, &dtb, initrd.as_ref());
        BootInfo {
            fdt,
            banks,
            dtb,
            initrd,
        }
    }))
}

fn reservations(fdt: &Fdt, dtb: &Span, initrd: Option<&Span>) -> Reservations {
    let mut holes = Reservations::new();
    let dtb_pages = pages(dtb);
    holes.push(dtb_pages.clone()).unwrap();
    if let Some(image) = initrd {
        assert!(
            !overlaps(image, &kernel_image()) && !overlaps(image, dtb),
            "initrd overlaps kernel or DTB"
        );
        holes.push(pages(image)).unwrap();
    }
    let mut reserve = |range: Span, from_table: bool| {
        if range.is_empty() || !overlaps(&aperture(), &range) {
            return;
        }
        // U-Boot can also list the DTB and initrd in the reservation table.
        // Do not mistake those entries for conflicting firmware ownership.
        if from_table
            && (range == *dtb
                || range == dtb_pages
                || initrd.is_some_and(|image| range == *image || range == pages(image)))
        {
            return;
        }
        assert!(
            !overlaps(&dtb_pages, &range)
                && !initrd.is_some_and(|image| overlaps(&pages(image), &range)),
            "boot data overlaps firmware reservation"
        );
        holes
            .push(pages(&range))
            .expect("too many firmware reservations");
    };
    for entry in fdt.memory_reservations() {
        reserve(span(entry.address().addr(), entry.size()), true);
    }
    if let Some(reserved) = fdt.find_all_nodes("/reserved-memory").next() {
        for node in reserved.children() {
            if node.property("status").and_then(|p| p.as_str()) == Some("disabled") {
                continue;
            }
            for reg in node.reg() {
                reserve(
                    span(
                        reg.starting_address.addr(),
                        reg.size.expect("missing reserved size"),
                    ),
                    false,
                );
            }
        }
    }
    holes.sort_unstable_by_key(|r| r.start);
    holes
}

fn memory_banks(fdt: &Fdt, dtb: &Span, initrd: Option<&Span>) -> Banks {
    let holes = reservations(fdt, dtb, initrd);
    let dtb_pages = pages(dtb);
    let mut banks = Banks::new();
    let mut found_dtb = false;
    let mut found_image = initrd.is_none();
    for node in fdt.find_all_nodes("/memory") {
        if node.property("status").and_then(|p| p.as_str()) == Some("disabled") {
            continue;
        }
        for reg in node.reg() {
            let ram = span(
                reg.starting_address.addr(),
                reg.size.expect("missing memory size"),
            );
            let start = ram.start.max(aperture().start);
            let end = ram.end.min(aperture().end);
            if start >= end {
                continue;
            }
            let ram = start.next_multiple_of(PAGE)..(end & !(PAGE - 1));
            found_dtb |= contains(&ram, &dtb_pages);
            found_image |= initrd.is_some_and(|image| contains(&ram, &pages(image)));
            add_ram(&mut banks, ram, &holes);
        }
    }
    assert!(
        found_dtb && found_image,
        "DTB or initrd outside described RAM"
    );
    for bank in boards::MEMORY_BANKS {
        if let MemoryBank::MMIO(range) = bank {
            banks
                .push(MemoryBank::MMIO(*range))
                .expect("too many banks");
        }
    }
    banks
}

// A running high-water mark merges overlapping and duplicate holes. Firmware
// memory (including no-map nodes) is absent from the permanent direct map.
fn add_ram(banks: &mut Banks, ram: Span, holes: &[Span]) {
    let mut cursor = ram.start;
    let mut add = |start, end| {
        if start < end {
            banks
                .push(MemoryBank::RAM((
                    PhysicalAddress::new(start),
                    PhysicalAddress::new(end),
                )))
                .expect("too many RAM banks");
        }
    };
    for hole in holes {
        if hole.start >= ram.end {
            break;
        }
        add(cursor, hole.start);
        cursor = cursor.max(hole.end);
    }
    add(cursor, ram.end);
}

impl BootInfo {
    // Map only the boot payloads back into the holes. Retain byte-accurate
    // bounds for the block driver even when a payload shares a boundary page.
    pub fn boot_regions(&self) -> impl Iterator<Item = MemoryRegion> {
        let dtb = pages(&self.dtb);
        let mut ranges = [Some(dtb.clone()), self.initrd.as_ref().map(pages)];
        if let Some(image) = &ranges[1]
            && overlaps(&dtb, image)
        {
            ranges = [
                Some(dtb.start.min(image.start)..dtb.end.max(image.end)),
                None,
            ];
        }
        ranges.into_iter().flatten().map(|range| MemoryRegion {
            base: PhysicalAddress::new(range.start),
            size: range.len(),
            is_reserved: true,
            flags: MemFlags::READ | MemFlags::WRITE,
            memory_type: MemType::Normal(CachePolicy::WriteBack),
            name: "boot payload",
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blueos_test_macro::test;

    #[test]
    fn initrd_bounds_preserve_exact_size_and_reserve_full_pages() {
        assert_eq!(initrd_range(None, None), Ok(None));
        assert!(initrd_range(Some(PAGE), None).is_err());
        assert!(initrd_range(None, Some(PAGE)).is_err());
        assert!(initrd_range(Some(PAGE), Some(PAGE)).is_err());
        assert!(initrd_range(Some(PAGE), Some(0)).is_err());
        let image = initrd_range(Some(PAGE + 512), Some(2 * PAGE + 512))
            .unwrap()
            .unwrap();
        assert_eq!(image.len(), PAGE);
        assert_eq!(pages(&image), PAGE..3 * PAGE);
    }

    #[test]
    fn firmware_holes_are_clipped_and_merged() {
        let mut banks = Banks::new();
        add_ram(
            &mut banks,
            2 * PAGE..12 * PAGE,
            &[
                0..3 * PAGE,
                5 * PAGE..7 * PAGE,
                5 * PAGE..7 * PAGE,
                6 * PAGE..8 * PAGE,
                11 * PAGE..13 * PAGE,
            ],
        );
        assert_eq!(banks.len(), 2);
        for (bank, expected) in banks.iter().zip([3 * PAGE..5 * PAGE, 8 * PAGE..11 * PAGE]) {
            let MemoryBank::RAM((start, end)) = bank else {
                panic!("expected RAM")
            };
            assert_eq!(start.into_raw()..end.into_raw(), expected);
        }
    }
}
