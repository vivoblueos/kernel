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

//! ELF startup parameters and stack preparation.

pub(crate) mod stack;

use self::stack::{StackError, StartupPlan};
use super::{
    adapters::KernelCodeCache,
    application::{Application, Group},
};
#[cfg(user_mode)]
use crate::{
    arch::page::PageEntry,
    error,
    mm::{
        address_space::{AddressSpace, UserStackStart},
        paging::PageFormat,
    },
};
use crate::{
    scheduler,
    thread::{Builder, CleanupError, Entry, Stack},
};
use alloc::boxed::Box;
use blueos_header::startup::{auxv, AuxvEntry, StartupArguments};
#[cfg(user_mode)]
use blueos_loader::LoadedExecutable;
use blueos_loader::{
    memory::{TargetAddress, TargetRange},
    CodeCache, ImageMapping, LoadedImage, ProgramHeaderTable,
};
use core::{
    convert::Infallible,
    ffi::{c_int, c_void},
    mem::size_of,
    ptr, slice,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StartupError {
    MissingEntry,
    MissingProgramHeaders,
    InvalidAddress,
    InvalidPageSize,
    TooManyArguments,
    StackTooSmall,
    CleanupUnavailable(CleanupError),
}

/// ELF auxiliary-vector entries shared by flat and paged startup stacks.
pub struct ElfAuxv {
    entries: [AuxvEntry; 6],
    first: usize,
    end: usize,
}

impl ElfAuxv {
    /// Use the main executable's entry and headers. Include `AT_PAGESZ` when
    /// the target ABI supplies a page size.
    pub fn new(
        entry: TargetAddress,
        program_headers: Option<ProgramHeaderTable>,
        interpreter_base: Option<TargetAddress>,
        page_size: Option<usize>,
    ) -> Result<Self, StartupError> {
        let entry = usize::try_from(entry.get()).map_err(|_| StartupError::InvalidAddress)?;
        let base = usize::try_from(interpreter_base.map_or(0, TargetAddress::get))
            .map_err(|_| StartupError::InvalidAddress)?;
        let (phdr_address, phent, phnum, first) = if let Some(phdr) = program_headers {
            let address =
                usize::try_from(phdr.address().get()).map_err(|_| StartupError::InvalidAddress)?;
            let phent = usize::from(phdr.entry_size());
            let native_phent = if size_of::<usize>() == 8 { 56 } else { 32 };
            if phent != native_phent || !address.is_multiple_of(size_of::<usize>()) {
                return Err(StartupError::InvalidAddress);
            }
            (address, phent, usize::from(phdr.count()), 0)
        } else {
            if interpreter_base.is_some() {
                return Err(StartupError::MissingProgramHeaders);
            }
            // Some freestanding executables omit the table from PT_LOAD.
            (0, 0, 0, 3)
        };
        if page_size.is_some_and(|size| !size.is_power_of_two()) {
            return Err(StartupError::InvalidPageSize);
        }
        let entries = [
            (auxv::AT_PHDR, phdr_address),
            (auxv::AT_PHENT, phent),
            (auxv::AT_PHNUM, phnum),
            (auxv::AT_ENTRY, entry),
            (auxv::AT_BASE, base),
            (auxv::AT_PAGESZ, page_size.unwrap_or_default()),
        ]
        .map(AuxvEntry::from);
        Ok(Self {
            entries,
            first,
            end: entries.len() - usize::from(page_size.is_none()),
        })
    }

    pub fn entries(&self) -> &[AuxvEntry] {
        &self.entries[self.first..self.end]
    }
}

/// Prepare ELF startup arguments and write them into the user stack.
#[cfg(user_mode)]
pub(crate) fn build_elf_user_stack(
    address_space: &AddressSpace,
    image: &LoadedExecutable<impl ImageMapping>,
    argv: &[&[u8]],
    envp: &[&[u8]],
    execfn: &[u8],
) -> Result<UserStackStart, error::Error> {
    let auxv = ElfAuxv::new(
        image.executable_entry(),
        image.program_headers(),
        image.interpreter_base(),
        Some(PageEntry::PAGE_SIZE),
    )
    .map_err(|_| error::code::EINVAL)?;
    #[cfg(virtio)]
    let random = crate::devices::virtio::startup_random_bytes();
    #[cfg(not(virtio))]
    let random = None;
    address_space.build_user_stack(&StartupArguments {
        argv,
        envp,
        auxv: auxv.entries(),
        execfn: Some(execfn),
        random: random.as_ref(),
    })
}

/// Owns an image and a stack containing its native ELF startup frame.
/// Strings, pointer arrays and auxiliary data all live in that allocation.
/// Moving the owner preserves every exported address. This is a stack-layout
/// adapter, not a claim of complete Linux/glibc runtime compatibility.
#[must_use = "retain the image and stack until application execution finishes"]
pub struct StartupStorage<A: ImageMapping> {
    image: LoadedImage<A>,
    stack: Stack,
    words: usize,
}

impl<A: ImageMapping> StartupStorage<A> {
    /// Build a standalone startup stack from arguments and resolved auxv entries.
    /// Use `ElfAuxv` to derive the standard entries from the loaded image.
    pub fn new(
        image: LoadedImage<A>,
        mut stack: Stack,
        args: StartupArguments<'_>,
    ) -> Result<Self, StartupError> {
        image.entry().ok_or(StartupError::MissingEntry)?;
        image
            .program_headers()
            .ok_or(StartupError::MissingProgramHeaders)?;
        if args.argv.len() > c_int::MAX as usize {
            return Err(StartupError::TooManyArguments);
        }
        let plan =
            StartupPlan::new(stack.base().addr(), stack.top().addr(), &args).map_err(|error| {
                match error {
                    StackError::InvalidArguments => StartupError::InvalidAddress,
                    StackError::TooSmall => StartupError::StackTooSmall,
                }
            })?;
        let frame = stack
            .reserve_top(plan.len())
            .ok_or(StartupError::StackTooSmall)?;
        plan.write(|address, bytes| {
            // SAFETY: the plan bounds each write to the reserved range and
            // `frame` retains the stack allocation's provenance. The input
            // buffers are disjoint from the exclusively owned stack.
            unsafe {
                ptr::copy_nonoverlapping(
                    bytes.as_ptr(),
                    frame.add(address - plan.sp()),
                    bytes.len(),
                );
            }
            Ok::<_, Infallible>(())
        })
        .unwrap();
        Ok(Self {
            image,
            stack,
            words: plan.frame_words(),
        })
    }

    pub fn image(&self) -> &LoadedImage<A> {
        &self.image
    }
    pub fn initial_sp(&self) -> *const usize {
        self.stack.top().cast()
    }
    pub fn initial_words(&self) -> &[usize] {
        // SAFETY: construction initialized this exact frame, retained by self.
        unsafe { slice::from_raw_parts(self.initial_sp(), self.words) }
    }

    /// Prepare an application without scheduling it. Configure the main thread
    /// through Application::thread(), then call Application::start(). The image
    /// and initial stack survive all member threads and their deferred cleanup.
    /// Dropping a prepared application cancels startup and releases its resources.
    ///
    /// # Safety
    /// The image must be trusted native code using the ELF initial-stack entry
    /// convention and must never return from its entry. Its mapping must expose
    /// executable backing in the kernel's flat address space. The caller must
    /// satisfy code publication on every CPU where it may run. All image users
    /// must be application members created through CreateThread; pointers must
    /// not escape this lifetime. Normal exit is coordinated by the main thread,
    /// after children have joined or detached and can finish cooperatively.
    pub unsafe fn into_application(self) -> Result<Application, StartupError>
    where
        A: Send + 'static,
    {
        let data = Box::new(EntryData {
            sp: self.stack.top() as usize,
            image: self.image,
        });
        let pointer = ptr::from_ref(data.as_ref()).cast_mut().cast::<c_void>();
        // Prepare before registering a thread, so failure drops the image and
        // stack in the caller's context without leaving a global queue entry.
        let group = Group::prepare(data);
        let cleanup = group
            .main_cleanup()
            .map_err(StartupError::CleanupUnavailable)?;
        let thread = Builder::new(Entry::Posix(bootstrap::<A>, pointer))
            .set_stack(self.stack)
            .build();
        thread.lock().set_deferred_cleanup(cleanup);
        Ok(group.install(thread))
    }
}

// Held by the application group, not by an abandoned bootstrap stack frame.
#[must_use = "the application group retains this image through all member cleanups"]
struct EntryData<A: ImageMapping> {
    image: LoadedImage<A>,
    sp: usize,
}

extern "C" fn bootstrap<A: ImageMapping>(pointer: *mut c_void) {
    // SAFETY: into_application retains this immutable owner through member cleanup.
    let data = unsafe { &*pointer.cast::<EntryData<A>>() };
    let allocation = data.image.allocation();
    // Refresh the current CPU after scheduling as well. This does not replace
    // the caller's host-wide publication duty for subsequent migration.
    if KernelCodeCache::new()
        .synchronize(TargetRange::new(allocation.base(), allocation.len()))
        .is_err()
    {
        scheduler::retire_me();
    }
    let entry = data.image.entry().unwrap().get() as usize;
    // SAFETY: the caller authorizes native execution; the image and the
    // original stack allocation are retained through thread retirement.
    unsafe { enter_elf(entry, data.sp) }
}

#[cfg(any(target_arch = "riscv32", target_arch = "riscv64"))]
#[unsafe(naked)]
unsafe extern "C" fn enter_elf(_entry: usize, _sp: usize) -> ! {
    core::arch::naked_asm!("mv t0, a0", "mv sp, a1", "li a0, 0", "li ra, 0", "jr t0");
}

#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
unsafe extern "C" fn enter_elf(_entry: usize, _sp: usize) -> ! {
    core::arch::naked_asm!(
        "mov x16, x0",
        "mov sp, x1",
        "mov x0, xzr",
        "mov x30, xzr",
        "br x16"
    );
}
