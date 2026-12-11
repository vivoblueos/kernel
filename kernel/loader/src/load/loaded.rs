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

//! The public owner of a fully finalized standalone image.

use crate::{
    image::SealedImage,
    memory::{ProtectionLevel, TargetAddress},
    ImageMapping, LifecyclePlan, ProgramHeaderTable,
};

/// Retains image backing and its validated runtime addresses.
///
/// Move this owner into the application or runtime that retains the image.
/// Before dropping it, the host must finish execution, any desired finalization
/// and all other uses of its code or data. Drop only releases the mapping;
/// it does not run lifecycle callbacks or stop executing threads.
#[must_use = "retain the loaded image for as long as its code or data is in use"]
pub struct LoadedImage<A: ImageMapping> {
    program_headers: Option<ProgramHeaderTable>,
    allocation: A,
    entry: Option<TargetAddress>,
    lifecycle: LifecyclePlan,
}

impl<A: ImageMapping> LoadedImage<A> {
    pub(crate) fn from_sealed(image: SealedImage<A>) -> Self {
        Self {
            program_headers: image.program_headers,
            allocation: image.allocation,
            entry: image.entry,
            lifecycle: image.lifecycle,
        }
    }

    /// Backend-owned mapping, retained until this image is dropped.
    pub const fn allocation(&self) -> &A {
        &self.allocation
    }

    /// Transfer the finalized mapping to its runtime owner.
    pub fn into_allocation(self) -> A {
        self.allocation
    }

    /// Runtime entry address. Executable requests always return Some, even
    /// when the runtime address is zero; a shared object may have no entry.
    pub const fn entry(&self) -> Option<TargetAddress> {
        self.entry
    }

    /// Complete readable in-image table, if the ELF maps it through PT_LOAD.
    /// None does not invalidate loading; hosts requiring AT_PHDR must reject
    /// startup or supply an appropriate mapping rather than invent an address.
    pub const fn program_headers(&self) -> Option<ProgramHeaderTable> {
        self.program_headers
    }

    /// Ordered runtime callback addresses, not yet executed by the loader.
    pub const fn lifecycle(&self) -> &LifecyclePlan {
        &self.lifecycle
    }

    /// Protection actually provided by the backend for this mapping.
    pub fn protection_level(&self) -> ProtectionLevel {
        self.allocation.protection_level()
    }
}

/// Owns both mappings and describes the entry point for process startup.
#[must_use = "keep the executable and its interpreter mapped while the process runs"]
pub struct LoadedExecutable<A: ImageMapping> {
    pub(super) _executable: A,
    pub(super) _interpreter: Option<A>,
    pub(super) entry: TargetAddress,
    pub(super) executable_entry: TargetAddress,
    pub(super) program_headers: Option<ProgramHeaderTable>,
    pub(super) interpreter_base: Option<TargetAddress>,
}

impl<A: ImageMapping> LoadedExecutable<A> {
    /// CPU entry point, which is in the interpreter when PT_INTERP is present.
    pub const fn entry(&self) -> TargetAddress {
        self.entry
    }

    /// Let the host publish both mappings after the loader finished them.
    /// The callback runs for the executable first and the interpreter last.
    pub fn publish<E>(&self, mut publish: impl FnMut(&A) -> Result<(), E>) -> Result<(), E> {
        publish(&self._executable)?;
        if let Some(interpreter) = &self._interpreter {
            publish(interpreter)?;
        }
        Ok(())
    }

    /// Main program entry for AT_ENTRY.
    pub const fn executable_entry(&self) -> TargetAddress {
        self.executable_entry
    }

    /// Main program headers for AT_PHDR, AT_PHENT, and AT_PHNUM.
    pub const fn program_headers(&self) -> Option<ProgramHeaderTable> {
        self.program_headers
    }

    /// Interpreter load bias for AT_BASE.
    pub const fn interpreter_base(&self) -> Option<TargetAddress> {
        self.interpreter_base
    }
}
