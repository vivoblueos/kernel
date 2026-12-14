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

//! Kernel entry points for loading ELF images into flat and paged memory.

use super::adapters::{FlatImageAllocation, KernelCodeCache, MemoryMapper};
#[cfg(user_mode)]
use crate::{
    arch::{self, page::PageEntry, Aarch64CodeCache},
    mm::{
        address_space::AddressSpace, paging::PageFormat, AddressSpaceImageAllocator,
        AddressSpaceImageMapping, PhysicalAddress,
    },
    support::DisableInterruptGuard,
};
#[cfg(user_mode)]
use alloc::sync::Arc;
#[cfg(user_mode)]
use blueos_loader::{
    error::{ErrorContext, LoadErrorKind, LoadStage},
    load_executable, plan_executable, LoadError, LoadedExecutable,
};
use blueos_loader::{
    load_elf, profile::LoadLimits, ElfReader, LoadRequest, LoadResult, LoadedImage,
};
#[cfg(user_mode)]
use core::ffi::CStr;

/// Native loader profile selected by the build target.
#[cfg(target_arch = "riscv32")]
pub fn board_load_profile() -> blueos_loader::profile::LoadProfile {
    blueos_loader::profile::LoadProfile::riscv32()
}

#[cfg(target_arch = "riscv64")]
pub fn board_load_profile() -> blueos_loader::profile::LoadProfile {
    blueos_loader::profile::LoadProfile::riscv64()
}

#[cfg(target_arch = "aarch64")]
pub fn board_load_profile() -> blueos_loader::profile::LoadProfile {
    blueos_loader::profile::LoadProfile::aarch64()
}

/// Default load request using the native profile.
pub fn load_request() -> LoadRequest {
    LoadRequest::new(board_load_profile(), LoadLimits::DEFAULT)
}

/// Load and finalize one standalone image through a host-provided reader.
///
/// Relocatable (`ET_DYN`) images use the kernel heap. Fixed-address (`ET_EXEC`)
/// images use the shared platform table installed by `init_fixed_regions`.
/// The backend checks the ELF's requested range and claims a region before
/// changing bytes. Without an authorized region, fixed placement is rejected.
/// The returned image retains its mapping and entry/lifecycle addresses; it
/// does not execute them.
/// With VFS enabled, callers can pass `VfsElfReader::new(file)?` after opening
/// a regular file through `vfs::open_path()`. This also works on direct RTOS
/// threads without a Process or a file descriptor table.
///
/// Code publication is current-execution-context only. The caller must keep
/// the image's execution on this context until a host-wide rendezvous is used;
/// otherwise it must provide a different `CodeCache` backend.
pub fn load_image<R: ElfReader>(reader: R) -> LoadResult<LoadedImage<FlatImageAllocation>> {
    let mut allocator = MemoryMapper::new();
    let mut cache = KernelCodeCache::new();
    load_elf(reader, load_request(), &mut allocator, &mut cache)
}

/// Load an executable and its optional ELF interpreter into a user address space.
/// `previous_root` is restored after mapping the images.
#[cfg(user_mode)]
pub(crate) fn load_user_elf(
    reader: impl ElfReader,
    address_space: &Arc<AddressSpace>,
    previous_root: Option<PhysicalAddress>,
) -> LoadResult<LoadedExecutable<AddressSpaceImageMapping>> {
    let plan = plan_executable(reader, load_request(), PageEntry::PAGE_SIZE as u64)?;
    let interpreter = plan
        .interpreter_path()
        .map(open_interpreter)
        .transpose()
        .map_err(|error| error.at_stage(LoadStage::Plan))?;

    let _irq = DisableInterruptGuard::new();
    let root = address_space.root_address();
    arch::switch_user_address_space(previous_root, Some(root));
    let result = load_executable(
        plan,
        interpreter,
        AddressSpaceImageAllocator::new(address_space.clone()),
        &mut Aarch64CodeCache::new(),
    );
    arch::switch_user_address_space(Some(root), previous_root);
    result
}

#[cfg(all(user_mode, enable_vfs))]
fn open_interpreter(path: &CStr) -> LoadResult<super::adapters::VfsElfReader> {
    let path = path
        .to_str()
        .map_err(|_| LoadError::new(LoadErrorKind::BadElf, ErrorContext::None))?;
    let file = crate::vfs::path::open_path(path, libc::O_RDONLY, 0).map_err(|error| {
        log::warn!("Cannot open ELF interpreter {}: {}", path, error);
        LoadError::new(LoadErrorKind::Io, ErrorContext::None)
    })?;
    super::adapters::VfsElfReader::new(file)
}

#[cfg(all(user_mode, not(enable_vfs)))]
fn open_interpreter(_path: &CStr) -> LoadResult<super::adapters::SliceElfReader<'static>> {
    Err(LoadError::new(
        LoadErrorKind::UnsupportedByProfile,
        ErrorContext::None,
    ))
}
