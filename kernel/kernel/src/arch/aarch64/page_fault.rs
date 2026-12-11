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

use crate::mm::{
    page_fault::{FaultAccess, PageFaultInfo, PageFaultKind},
    VirtualAddress,
};
use aarch64_cpu::registers::ESR_EL1;

fn data_abort_access(iss: u64) -> FaultAccess {
    const CM: u64 = 1 << 8;
    const WNR: u64 = 1 << 6;
    if iss & CM != 0 {
        FaultAccess::CacheMaintenanceOrAddressTranslation
    } else if iss & WNR != 0 {
        FaultAccess::Write
    } else {
        FaultAccess::Read
    }
}

pub(super) fn decode(esr: u64, read_far: impl FnOnce() -> u64) -> Option<PageFaultInfo> {
    use ESR_EL1::EC::Value::*;

    let iss = ESR_EL1::ISS.read(esr);
    let access = match ESR_EL1::EC.read_as_enum(esr)? {
        InstrAbortLowerEL | InstrAbortCurrentEL => FaultAccess::Execute,
        DataAbortLowerEL | DataAbortCurrentEL => data_abort_access(iss),
        _ => return None,
    };
    let fsc = (iss & 0x3f) as u8;
    let kind = match fsc >> 2 {
        0b00 => PageFaultKind::AddressSize,
        0b01 => PageFaultKind::Translation,
        0b10 => PageFaultKind::AccessFlag,
        0b11 => PageFaultKind::Permission,
        _ => return None,
    };
    Some(PageFaultInfo {
        access,
        fault_address: Some(VirtualAddress::new(read_far() as usize)),
        kind: Some(kind),
        // For an address size fault, level zero can also indicate a TTBR fault.
        level: Some(fsc & 0b11),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use blueos_test_macro::test;

    #[test]
    fn decodes_abort_context() {
        for (ec, iss, access) in [
            (0x20, 0x07, FaultAccess::Execute),
            (0x21, 0x07, FaultAccess::Execute),
            (0x24, 0x07, FaultAccess::Read),
            (0x25, 0x47, FaultAccess::Write),
            (
                0x25,
                0x147,
                FaultAccess::CacheMaintenanceOrAddressTranslation,
            ),
        ] {
            let esr = (ec << 26) | iss;
            assert_eq!(
                decode(esr, || 0xc000),
                Some(PageFaultInfo {
                    kind: Some(PageFaultKind::Translation),
                    level: Some(3),
                    access,
                    fault_address: Some(VirtualAddress::new(0xc000)),
                })
            );
        }
    }

    #[test]
    fn distinguishes_page_faults_from_other_syndromes() {
        let data_abort = 0x25 << 26;
        let kinds = [
            PageFaultKind::AddressSize,
            PageFaultKind::Translation,
            PageFaultKind::AccessFlag,
            PageFaultKind::Permission,
        ];
        for fsc in 0..64 {
            let fault = decode(data_abort | fsc, || {
                assert!(fsc < 16);
                0
            });
            assert_eq!(
                fault.map(|f| (f.kind, f.level)),
                kinds
                    .get((fsc / 4) as usize)
                    .map(|&kind| (Some(kind), Some((fsc % 4) as u8)))
            );
        }
        assert!(decode((0x15 << 26) | 0x07, || unreachable!()).is_none());
    }
}

#[cfg(all(test, user_mode))]
mod user_tests {
    use crate::{
        arch,
        loader::adapters::SliceElfReader,
        mm::MemFlags,
        process::{ProcessManager, ProcessState},
        scheduler, thread,
        time::Tick,
    };
    use alloc::sync::Arc;
    use blueos_test_macro::test;

    // A user thread touches one anonymous data page, records its initial value
    // plus one on its stack, then touches the lower guard. Reaching the final
    // store or failing to resume after the first load makes the test fail.
    core::arch::global_asm!(
        ".pushsection .rodata",
        ".balign 4",
        "blueos_test_fault_start:",
        // ELF64 header followed by RX and RW PT_LOADs. The RW segment has
        // eight file bytes and a zero-filled tail; the intervening VA is a hole.
        ".byte 0x7f, 0x45, 0x4c, 0x46, 2, 1, 1",
        ".zero 9",
        ".short 2, 183",
        ".long 1",
        ".quad {pc}, 64, 0",
        ".long 0",
        ".short 64, 56, 2, 0, 0, 0",
        ".long 1, 5",
        ".quad 2f-blueos_test_fault_start, {pc}, 0, 3f-2f, 3f-2f, 4",
        ".long 1, 6",
        ".quad 3f-blueos_test_fault_start, {elf_data}, 0, 8, 8192, 4",
        "2:",
        "mov x2, {elf_data}",
        "ldr x3, [x2]",
        "ldr x4, [x2, #8]",
        "add x3, x3, x4",
        "str x3, [x2, #8]",
        "mov x0, {data}",
        "ldr x1, [x0]",
        "add x1, x1, #1",
        "str x1, [x0]",
        "str x1, [sp]",
        "stur xzr, [sp, #-8]",
        "str xzr, [sp]",
        "1: b 1b",
        "3: .quad 42",
        "blueos_test_fault_end:",
        ".popsection",
        data = const DATA,
        pc = const PC,
        elf_data = const ELF_DATA,
    );
    unsafe extern "C" {
        static blueos_test_fault_start: u8;
        static blueos_test_fault_end: u8;
    }
    const DATA: usize = 0x40000;
    const PC: usize = 0x10000;
    const ELF_DATA: usize = 0x20000;

    #[test]
    fn el0_demand_pages_elf_and_stack_and_retires_on_guard() {
        // The loader needs more stack than the release-mode test thread has.
        let done = Arc::new(crate::sync::ConstBarrier::<2>::new());
        let worker_done = done.clone();
        let worker =
            thread::Builder::new(thread::Entry::Closure(alloc::boxed::Box::new(move || {
                exercise();
                worker_done.wait();
            })))
            .set_stack(thread::Stack::from_size(16384).unwrap())
            .build();
        scheduler::queue_ready_thread(thread::IDLE, worker).unwrap();
        done.wait();
    }

    fn exercise() {
        let start = &raw const blueos_test_fault_start;
        let len = (&raw const blueos_test_fault_end).addr() - start.addr();
        // SAFETY: both labels bound a static test ELF in .rodata.
        let elf = unsafe { core::slice::from_raw_parts(start, len) };
        let manager = ProcessManager::get();
        let rw = MemFlags::USER | MemFlags::READ | MemFlags::WRITE;
        const PAGE: usize = 4096;
        // The second process executes after the first one has faulted and exited.
        for _ in 0..2 {
            let proc = manager
                .create_process(Arc::downgrade(manager.root_process()))
                .unwrap();
            let space = proc.address_space();
            let stack = space.init_user_stack(PAGE).unwrap();
            space.reserve_anonymous(DATA, DATA + PAGE, rw).unwrap();
            {
                // Check the scheduler's view of the active root across a switch.
                let _irq = crate::support::DisableInterruptGuard::new();
                let root = space.root_address();
                assert_eq!(arch::active_user_root(), None);
                arch::switch_user_address_space(None, Some(root));
                assert_eq!(arch::active_user_root(), Some(root));
                arch::switch_user_address_space(Some(root), None);
                assert_eq!(arch::active_user_root(), None);
            }
            let loaded =
                crate::loader::load_user_elf(SliceElfReader::new(elf), space).unwrap();
            assert_eq!(loaded.entry().get(), PC as u64);
            core::mem::forget(loaded);
            let mut word = [0; 8];
            assert!(space.read_image(PC, &mut word).is_err());
            assert!(space.read_image(ELF_DATA, &mut word).is_err());
            assert_eq!(
                space.find_containing(PC).unwrap().flags(),
                MemFlags::USER | MemFlags::READ | MemFlags::EXECUTE
            );
            assert_eq!(
                space.find_containing(PC + PAGE).unwrap().flags(),
                MemFlags::USER
            );

            let t = thread::Builder::user(PC, stack.bottom())
                .set_stack(thread::Stack::from_size(16384).unwrap())
                .build();
            assert!(proc.add_thread(t.clone()));
            scheduler::queue_ready_thread(thread::IDLE, t).unwrap();
            let deadline = Tick::after(Tick::from_millis(5000));
            while proc.state() != ProcessState::Dead {
                assert!(!deadline.is_elapsed());
                scheduler::yield_me();
            }
            space.read_image(stack.bottom(), &mut word).unwrap();
            assert_eq!(u64::from_le_bytes(word), 1);
            space.read_image(DATA, &mut word).unwrap();
            assert_eq!(u64::from_le_bytes(word), 1);
            space.read_image(ELF_DATA + 8, &mut word).unwrap();
            assert_eq!(u64::from_le_bytes(word), 42);
            assert!(space.read_image(ELF_DATA + PAGE, &mut word).is_err());
        }
    }
}
