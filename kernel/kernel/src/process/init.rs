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

use super::ProcessManager;

#[cfg(all(user_mode, target_board = "qemu_virt64_aarch64", not(test)))]
use alloc::sync::Arc;

/// Candidate init programs on the rootfs, tried in order before the embedded
/// launcher.
#[cfg(all(user_mode, target_board = "qemu_virt64_aarch64", not(test)))]
const ROOTFS_INIT_EXEC_PATHS: &[&str] = &["/sbin/init", "/etc/init", "/bin/init", "/bin/sh"];

/// The first user ELF image, embedded into the kernel image at compile time.
#[cfg(all(user_mode, target_board = "qemu_virt64_aarch64", not(test)))]
static LAUNCHER_ELF: &[u8] = include_bytes!(env!("LAUNCHER_ELF_PATH"));

/// Spawn the first user-mode process end to end.
///
/// Builds a child process under the root and prepares its user stack, then
/// tries each path in [`ROOTFS_INIT_EXEC_PATHS`] on the rootfs. The first one
/// that loads becomes the init process; if none loads, the embedded
/// [`LAUNCHER_ELF`] is used instead.
///
/// Per path 3, the user table is activated for the duration of the loader
/// pipeline so `write_image`, `zero_image`, and `CodeCache::synchronize`
/// translate user VAs through hardware `TTBR0`, then deactivated before the
/// thread is forged — the first context switch re-activates it and `eret`s to
/// EL0 at the entry.
///
/// Every failure is logged and skipped (no panic): a missing image or a stack
/// shortage must not abort the kernel bring-up that already started the
/// scheduler-bound kernel threads in [`crate::boot::init_apps`].
#[cfg(all(user_mode, target_board = "qemu_virt64_aarch64", not(test)))]
#[inline(never)]
pub fn init_user_app() {
    let root = ProcessManager::get().root_process();
    let proc = match ProcessManager::get().create_process(Arc::downgrade(root)) {
        Ok(proc) => proc,
        Err(err) => {
            log::warn!("init_user_app: create_process failed: {}", err);
            return;
        }
    };
    let aspace = proc.address_space().clone();

    // Prepare the initial user stack: backing pages, then the argc/argv/envp/auxv
    // startup frame. The returned SP is the 16-byte-aligned first EL0 SP.
    let stack_size = blueos_kconfig::CONFIG_MAIN_THREAD_STACK_SIZE as usize;
    if let Err(err) = aspace.init_user_stack(stack_size) {
        log::warn!("init_user_app: init_user_stack failed: {}", err);
        return;
    }

    // A failed load releases its own image range through the mapping's Drop,
    // so the same address space is reusable for the next candidate and for
    // the embedded fallback.
    #[cfg(enable_vfs)]
    for &init_name in ROOTFS_INIT_EXEC_PATHS {
        use crate::{mm::VfsElfReader, vfs::path::open_path};
        let file = match open_path(init_name, libc::O_RDONLY, 0) {
            Ok(file) => file,
            Err(_) => continue,
        };
        let argv = [init_name.as_bytes()];
        let start = match aspace.build_user_stack(&argv, &[], &[]) {
            Ok(start) => start,
            Err(err) => {
                log::warn!(
                    "init_user_app: build_user_stack({}) failed: {}",
                    init_name,
                    err
                );
                continue;
            }
        };
        if spawn_user_elf(
            &proc,
            &aspace,
            stack_size,
            init_name,
            start.sp(),
            VfsElfReader::new(&file),
        ) {
            return;
        }
    }

    // Fallback: feed the embedded ELF bytes to the loader pipeline. The slice
    // reader issues positional reads over the in-image `.rodata` bytes — no
    // VFS, no virtio, no full-image heap buffer; the bytes flow reader →
    // loader's 512-byte scratch → user pages.
    #[cfg(all(user_mode, target_board = "qemu_virt64_aarch64", not(test)))]
    {
        use crate::loader::adapters::SliceElfReader;
        let start = match aspace.build_user_stack(&[b"exec_launcher"], &[], &[]) {
            Ok(start) => start,
            Err(err) => {
                log::warn!("init_user_app: build_user_stack failed: {}", err);
                return;
            }
        };
        spawn_user_elf(
            &proc,
            &aspace,
            stack_size,
            "exec_launcher",
            start.sp(),
            SliceElfReader::new(LAUNCHER_ELF),
        );
    }
}

/// Load `reader` into `aspace` and start it as the user thread of `proc`.
///
/// Returns `true` once the thread is enqueued; `false` after logging a failed
/// load, with kernel-only TTBR0 restored and the partial image range released.
#[cfg(all(user_mode, target_board = "qemu_virt64_aarch64", not(test)))]
fn spawn_user_elf<R: blueos_loader::ElfReader>(
    proc: &Arc<crate::process::Process>,
    aspace: &Arc<crate::mm::address_space::AddressSpace>,
    stack_size: usize,
    name: &str,
    sp: usize,
    reader: R,
) -> bool {
    use crate::{arch::Aarch64CodeCache, mm::AddressSpaceImageAllocator};
    use blueos_loader::{memory::TargetAddress, profile, LoadRequest, LoadedImage};

    // Path 3: activate the user table for the duration of the loader pipeline
    // so write_image/zero_image and CodeCache::synchronize translate user VAs
    // through hardware TTBR0 rather than software walks. This runs before
    // start_schedule, so this activation is a non-concurrent transient — no
    // scheduler, no other cores, no threads can touch TTBR0 in parallel.
    crate::arch::switch_user_address_space(None, Some(aspace.root_address()));

    let loaded: LoadedImage<_> = match blueos_loader::load_elf(
        reader,
        LoadRequest::new(
            profile::LoadProfile::aarch64(),
            profile::LoadLimits::DEFAULT,
        ),
        AddressSpaceImageAllocator::new(aspace.clone()),
        &mut Aarch64CodeCache::new(),
    ) {
        Ok(loaded) => loaded,
        Err(err) => {
            // Deactivate before returning so a failed load does not leak an
            // active user table into the rest of bring-up.
            crate::arch::switch_user_address_space(Some(aspace.root_address()), None);
            log::warn!(
                "init_user_app: loader pipeline failed for {}: {:?}",
                name,
                err
            );
            return false;
        }
    };

    // Load done: drop back to kernel-only TTBR0 (TTBR1 is unchanged). Entry
    // extraction, kernel-stack allocation, and spawn are all kernel-side and
    // never touch user VAs. The scheduler re-activates this table on the first
    // context switch into the user thread.
    crate::arch::switch_user_address_space(Some(aspace.root_address()), None);

    let entry: TargetAddress = match loaded.entry() {
        Some(entry) => entry,
        None => {
            log::warn!("init_user_app: {} has no entry point", name);
            return false;
        }
    };
    let pc = entry.get() as usize;

    // Kernel-side stack for the user thread's saved context.
    let kstack = match crate::thread::Stack::from_size(stack_size) {
        Some(stack) => stack,
        None => {
            log::warn!("init_user_app: kernel stack allocation failed");
            return false;
        }
    };
    // `.start()` enqueues the thread ready (GlobalQueueVisitor::add +
    // queue_ready_thread); the first schedule picks it up.
    let node = crate::thread::Builder::user(pc, sp)
        .set_stack(kstack)
        .start();
    if !proc.add_thread(node) {
        log::warn!("init_user_app: user thread already linked to a process");
    }

    // Leak the loaded image: it owns the `AddressSpaceImageMapping` that backs
    // the user pages the thread now executes. `LoadedImage` has no
    // take-ownership accessor (the old `into_mapping()` was removed), so forget
    // the whole image — its `Drop` is skipped, which in turn skips the
    // mapping's `Drop` (the `release_image` in `AddressSpaceImageMapping::drop`),
    // keeping the backing alive for the life of the booted image. A clean
    // teardown path is D-trap-fault/exit work.
    core::mem::forget(loaded);
    log::info!(
        "init_user_app: spawned user process {} at pc={:#x} sp={:#x}",
        name,
        pc,
        sp
    );
    true
}
