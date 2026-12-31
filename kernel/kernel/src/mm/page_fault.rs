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

use super::VirtualAddress;
use core::fmt;

/// Cause of a page fault, when the architecture distinguishes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PageFaultKind {
    AddressSize,
    Translation,
    AccessFlag,
    Permission,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaultAccess {
    Execute,
    Read,
    Write,
    CacheMaintenanceOrAddressTranslation,
}

/// Information reported by the architecture for a faulting memory access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PageFaultInfo {
    pub access: FaultAccess,
    pub fault_address: Option<VirtualAddress>,
    pub kind: Option<PageFaultKind>,
    /// Hardware page-table level, when reported.
    pub level: Option<u8>,
}

impl fmt::Display for PageFaultInfo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Page fault")?;
        if let Some(kind) = self.kind {
            write!(f, ": {kind:?}")?;
        }
        if let Some(level) = self.level {
            write!(f, " at L{level}")?;
        }
        write!(f, ", access={:?}", self.access)?;
        if let Some(address) = self.fault_address {
            write!(f, ", addr={:#x}", address.into_raw())?;
        }
        Ok(())
    }
}

#[cfg(paging)]
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum UserFaultError {
    Unmapped,
    AccessDenied,
    Unsupported,
    OutOfMemory,
    #[cfg(enable_vfs)]
    BeyondEof,
    #[cfg(enable_vfs)]
    FileIo,
}

#[cfg(all(paging, enable_process))]
pub(crate) fn handle_user_page_fault(fault: &PageFaultInfo, pc: usize) {
    let process = crate::process::current_process().expect("EL0 page fault without a process");
    if let Err(reason) = process.address_space().resolve_page_fault(fault) {
        log::warn!("PID {}: {fault}, pc={pc:#x}, {reason:?}", process.pid().0);
        // Retirement switches stacks without unwinding the faulting stack.
        drop(process);
        crate::scheduler::retire_me();
    }
}
