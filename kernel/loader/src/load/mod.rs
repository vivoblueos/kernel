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

//! Complete standalone loading and ownership of its finalized result.
//! Internal image stages remain reusable by the later dynamic linker.

mod loaded;
pub use loaded::{LoadedExecutable, LoadedImage};

use crate::{
    error::{ErrorContext, LoadErrorKind, LoadStage, ProgramHeaderField},
    image::{ImageLoader, PlannedImage, PublishedImage},
    memory::TargetAddress,
    profile::{LoadLimits, LoadProfile, LoadPurpose},
    CodeCache, ElfReader, ImageAllocator, LoadError, LoadResult,
};
use alloc::ffi::CString;
use core::ffi::CStr;
use goblin::elf::program_header::{PT_GNU_PROPERTY, PT_INTERP, PT_TLS};

/// Parameters for one single-image loading attempt.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LoadRequest {
    profile: LoadProfile,
    limits: LoadLimits,
    purpose: LoadPurpose,
}

impl LoadRequest {
    /// Require an application entry unless changed to `SharedObject`.
    pub const fn new(profile: LoadProfile, limits: LoadLimits) -> Self {
        Self {
            profile,
            limits,
            purpose: LoadPurpose::Executable,
        }
    }

    pub const fn with_purpose(mut self, purpose: LoadPurpose) -> Self {
        self.purpose = purpose;
        self
    }

    pub const fn purpose(&self) -> LoadPurpose {
        self.purpose
    }

    pub const fn profile(&self) -> &LoadProfile {
        &self.profile
    }

    pub const fn limits(&self) -> &LoadLimits {
        &self.limits
    }
}

/// Load and finalize one self-contained ELF without executing its code.
///
/// Accepts fixed-address ET_EXEC and relocatable ET_DYN images admitted by
/// `request.profile()`. DT_NEEDED dependencies are rejected before allocation;
/// relocations must be NONE or supported explicit-addend RELATIVE records.
/// `SharedObject` permits a self-contained library without an entry, but does
/// not enable dependency loading or symbol binding.
///
/// The reader is consumed and released once copying completes, or on failure.
/// The host supplies its concrete reader, which may also be borrowed. The mapping must
/// outlive every use of the returned entry and lifecycle addresses. Loading
/// failures and discarding the result release backing through the mapping's
/// Drop implementation; they do not execute finalizers or restore old bytes.
///
/// The host supplies initial read/write backing, permission changes and code
/// cache synchronization. Successful loading does not initialize the application
/// runtime or authorize calls from a context incompatible with that backend.
///
/// Stack usage depends on concrete reader, allocator and mapping types as well
/// as backend calls; keep large backend state behind small owning or borrowed
/// handles.
pub fn load_elf<R, M, C>(
    reader: R,
    request: LoadRequest,
    allocator: M,
    cache: &mut C,
) -> LoadResult<LoadedImage<M::Allocation>>
where
    R: ElfReader,
    M: ImageAllocator,
    C: CodeCache + ?Sized,
{
    // Pass each stage's Result directly to the next to avoid materializing
    // large ControlFlow payloads for early returns.
    ImageLoader::new(reader, request)
        .admit()
        .and_then(|image| image.inspect())
        .and_then(|image| {
            if let Some(index) = image
                .program_headers()
                .iter()
                .position(|header| header.r#type() == PT_INTERP)
            {
                return Err(interpreter_not_supported(index as u16));
            }
            image.plan()
        })
        .and_then(|image| load_standalone(image, request, allocator, cache))
}

fn load_standalone<R, M, C>(
    image: PlannedImage<R>,
    request: LoadRequest,
    allocator: M,
    cache: &mut C,
) -> LoadResult<LoadedImage<M::Allocation>>
where
    R: ElfReader,
    M: ImageAllocator,
    C: CodeCache + ?Sized,
{
    if let Some(dynamic) = image.dynamic() {
        request
            .profile()
            .check_standalone_dynamic(dynamic)
            .map_err(|error| error.at_stage(LoadStage::Plan))?;
    }
    image
        .allocate(allocator)
        .and_then(|image| image.map())
        .and_then(|image| image.decode())
        .and_then(|image| image.relocate())
        .and_then(|image| image.seal(cache))
        .map(LoadedImage::from_sealed)
}

/// A planned main executable and the interpreter path the host must resolve.
#[must_use = "retain the plan and its reader for executable loading"]
pub struct ExecutablePlan<R: ElfReader> {
    image: PlannedImage<R>,
    request: LoadRequest,
    page_size: u64,
    interpreter_path: Option<CString>,
}

impl<R: ElfReader> ExecutablePlan<R> {
    /// Path supplied by PT_INTERP, if present.
    pub fn interpreter_path(&self) -> Option<&CStr> {
        self.interpreter_path.as_deref()
    }
}

/// Inspect and plan the main image before opening its interpreter or mapping it.
pub fn plan_executable<R: ElfReader>(
    reader: R,
    request: LoadRequest,
    page_size: u64,
) -> LoadResult<ExecutablePlan<R>> {
    if !page_size.is_power_of_two() {
        return Err(LoadError::new(
            LoadErrorKind::InvalidAlignment,
            ErrorContext::None,
        ));
    }
    let request = request.with_purpose(LoadPurpose::Executable);
    ImageLoader::new(reader, interpreted_request(request))
        .admit()
        .and_then(|image| image.inspect())
        .and_then(|image| {
            let interpreter_path = image
                .interpreter_path()
                .map_err(|error| error.at_stage(LoadStage::Plan))?;
            let planned = if interpreter_path.is_some() {
                image.plan_for_interpreter(page_size)
            } else {
                image.plan()
            };
            planned.map(|image| ExecutablePlan {
                image,
                request,
                page_size,
                interpreter_path,
            })
        })
}

/// Map a planned executable and its already-open interpreter, if required.
///
/// Supply an interpreter reader when [`ExecutablePlan::interpreter_path`]
/// returns a path, and omit it for a standalone executable.
/// For interpreted executables the allocator must map both images into the same
/// address space. The interpreter owns relocations, TLS, and RELRO protection.
/// The caller builds its auxiliary vector and starts at the returned entry.
pub fn load_executable<R, I, M, C>(
    plan: ExecutablePlan<R>,
    interpreter_reader: Option<I>,
    allocator: M,
    cache: &mut C,
) -> LoadResult<LoadedExecutable<M::Allocation>>
where
    R: ElfReader,
    I: ElfReader,
    M: ImageAllocator,
    C: CodeCache + ?Sized,
{
    let ExecutablePlan {
        image: executable,
        request,
        page_size,
        interpreter_path,
    } = plan;
    if interpreter_path.is_some() != interpreter_reader.is_some() {
        return Err(
            LoadError::new(LoadErrorKind::IncorrectLayout, ErrorContext::None)
                .at_stage(LoadStage::Plan),
        );
    }
    let Some(interpreter_reader) = interpreter_reader else {
        return load_standalone(executable, request, allocator, cache).and_then(|image| {
            let entry = image.entry().ok_or_else(missing_entry)?;
            Ok(LoadedExecutable {
                program_headers: image.program_headers(),
                entry,
                executable_entry: entry,
                interpreter_base: None,
                _executable: image.into_allocation(),
                _interpreter: None,
            })
        });
    };

    load_with_interpreter(
        executable,
        interpreter_reader,
        request,
        page_size,
        allocator,
        cache,
    )
}

// Keep the interpreter's planning frame off the standalone load path.
#[inline(never)]
fn load_with_interpreter<R, I, M, C>(
    executable: PlannedImage<R>,
    interpreter_reader: I,
    request: LoadRequest,
    page_size: u64,
    mut allocator: M,
    cache: &mut C,
) -> LoadResult<LoadedExecutable<M::Allocation>>
where
    R: ElfReader,
    I: ElfReader,
    M: ImageAllocator,
    C: CodeCache + ?Sized,
{
    let interpreter = ImageLoader::new(interpreter_reader, interpreted_request(request))
        .admit()
        .and_then(|image| image.inspect())
        .and_then(|image| {
            if let Some(index) = image
                .program_headers()
                .iter()
                .position(|header| header.r#type() == PT_INTERP)
            {
                return Err(interpreter_not_supported(index as u16));
            }
            image.plan_for_interpreter(page_size)
        })?;
    let executable = map_for_interpreter(executable, &mut allocator, cache)?;
    let interpreter = map_for_interpreter(interpreter, allocator, cache)?;
    Ok(LoadedExecutable {
        entry: interpreter.entry.ok_or_else(missing_entry)?,
        executable_entry: executable.entry.ok_or_else(missing_entry)?,
        program_headers: executable.program_headers,
        interpreter_base: Some(TargetAddress::new(interpreter.load_bias as u64)),
        _executable: executable.allocation,
        _interpreter: Some(interpreter.allocation),
    })
}

fn map_for_interpreter<R, M, C>(
    image: PlannedImage<R>,
    allocator: M,
    cache: &mut C,
) -> LoadResult<PublishedImage<M::Allocation>>
where
    R: ElfReader,
    M: ImageAllocator,
    C: CodeCache + ?Sized,
{
    image
        .allocate(allocator)
        .and_then(|image| image.map())
        .and_then(|image| image.hand_off(cache))
}

fn interpreted_request(mut request: LoadRequest) -> LoadRequest {
    request.profile =
        request
            .profile
            .with_additional_program_headers(&[PT_INTERP, PT_TLS, PT_GNU_PROPERTY]);
    request
}

fn missing_entry() -> LoadError {
    LoadError::new(LoadErrorKind::BadElf, ErrorContext::None).at_stage(LoadStage::Plan)
}

fn interpreter_not_supported(index: u16) -> LoadError {
    LoadError::program_header(
        index,
        ProgramHeaderField::UnsupportedInterpreter,
        u64::from(PT_INTERP),
        LoadErrorKind::UnsupportedByProfile,
    )
    .at_stage(LoadStage::Plan)
}
