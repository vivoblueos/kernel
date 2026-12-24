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

use crate::{
    arch::{aarch64::mmu, irq::IrqNumber},
    mm::{memory_bank::MemoryBank, PhysicalAddress},
};

pub const UART0_BASE_S: usize =
    mmu::kernel_phys_to_virt(PhysicalAddress::new(0x59303000)).into_raw();
pub const APBP_CLOCK: u32 = 0x16e3600;
pub const PL011_UART0_BASE: usize =
    mmu::kernel_phys_to_virt(PhysicalAddress::new(0x900_0000)).into_raw();
pub const PL011_UART0_IRQNUM: IrqNumber = IrqNumber::new(33);
pub const GENERIC_TIMER_IRQNUM: IrqNumber = IrqNumber::new(30);
pub const HEAP_SIZE: u64 = 16 * 1024 * 1024;
pub const PSCI_BASE: u32 = 0x84000000;
// QEMU virt with GICv3 places 16 CPUs in each Aff1 group, varying Aff0 first.
pub(crate) const CPU_AFFINITIES: [usize; blueos_kconfig::CONFIG_NUM_CORES as usize] = {
    let mut affinities = [0; blueos_kconfig::CONFIG_NUM_CORES as usize];
    let mut cpu = 0;
    while cpu < affinities.len() {
        affinities[cpu] = ((cpu / 16) << 8) | (cpu % 16);
        cpu += 1;
    }
    affinities
};
pub const GICD: usize = mmu::kernel_phys_to_virt(PhysicalAddress::new(0x8000000)).into_raw();
pub const GICR: usize = mmu::kernel_phys_to_virt(PhysicalAddress::new(0x80a0000)).into_raw();

// Match the QEMU RAM window for bootstrap mappings and frame metadata.
pub const PHYS_DRAM_BASE: u64 = 0x4000_0000;
pub const PHYS_DRAM_SIZE: u64 = blueos_kconfig::CONFIG_QEMU_RAM_SIZE_MIB as u64 * 1024 * 1024;

// Offset from the 2MiB-aligned base, published in the arm64 Image header.
pub const TEXT_OFFSET: u64 = blueos_kconfig::CONFIG_KERNEL_PHYS_BASE as u64 % (2 * 1024 * 1024);
pub const MEMORY_BANKS: &[MemoryBank] = &[
    MemoryBank::RAM((
        PhysicalAddress::new(PHYS_DRAM_BASE as usize),
        PhysicalAddress::new((PHYS_DRAM_BASE + PHYS_DRAM_SIZE) as usize),
    )),
    MemoryBank::MMIO((
        PhysicalAddress::new(0x0800_0000),
        PhysicalAddress::new(0x0801_0000),
    )),
    MemoryBank::MMIO((
        PhysicalAddress::new(0x080a_0000),
        PhysicalAddress::new(0x080a_0000 + blueos_kconfig::CONFIG_NUM_CORES as usize * 0x2_0000),
    )),
    MemoryBank::MMIO((
        PhysicalAddress::new(0x0900_0000),
        PhysicalAddress::new(0x0900_1000),
    )),
    MemoryBank::MMIO((
        PhysicalAddress::new(0x0a00_0000),
        PhysicalAddress::new(0x0a00_4000),
    )),
];
