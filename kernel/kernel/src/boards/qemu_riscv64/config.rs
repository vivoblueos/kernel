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

// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::{
    arch::irq::IrqNumber,
    mm::{memory_bank::MemoryBank, PhysicalAddress},
};

pub const PLIC_BASE: usize = 0x0c00_0000;
pub const NS16550_UART0_BASE: u32 = 0x1000_0000;
pub const NS16550_UART0_IRQNUM: IrqNumber = IrqNumber::new(10);

// Physical memory range for buddy allocator (QEMU virt defaults to 128MB).
pub const PHYS_DRAM_BASE: usize = 0x8000_0000;
pub const PHYS_DRAM_SIZE: usize = 128 * 1024 * 1024;

// Physical banks the shared paging layer enumerates: one RAM range carved for
// the kernel image, plus the MMIO windows a user program's process needs no
// access to but the kernel must know about.
pub const MEMORY_BANKS: &[MemoryBank] = &[
    MemoryBank::RAM((
        PhysicalAddress::new(PHYS_DRAM_BASE),
        PhysicalAddress::new(PHYS_DRAM_BASE + PHYS_DRAM_SIZE),
    )),
    // CLINT: per-hart timer and software-interrupt registers.
    MemoryBank::MMIO((
        PhysicalAddress::new(0x0200_0000),
        PhysicalAddress::new(0x0201_0000),
    )),
    // PLIC: interrupt controller, sized for the full hart/context range.
    MemoryBank::MMIO((
        PhysicalAddress::new(0x0c00_0000),
        PhysicalAddress::new(0x0c21_0000),
    )),
    // NS16550 UART0 followed by the virtio-mmio transports.
    MemoryBank::MMIO((
        PhysicalAddress::new(0x1000_0000),
        PhysicalAddress::new(0x1000_9000),
    )),
];
