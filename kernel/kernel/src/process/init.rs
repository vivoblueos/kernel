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
/// The user table is activated while the loader maps the prepared ELF images
/// so `write_image`, `zero_image`, and `CodeCache::synchronize`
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

    // Reserve the stack once. Each candidate builds its startup frame there.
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
        if spawn_user_elf(
            &proc,
            &aspace,
            stack_size,
            init_name,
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
        spawn_user_elf(
            &proc,
            &aspace,
            stack_size,
            "exec_launcher",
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
    reader: R,
) -> bool {
    let loaded = match crate::loader::load_user_elf(reader, aspace, None) {
        Ok(loaded) => loaded,
        Err(err) => {
            log::warn!(
                "init_user_app: loader pipeline failed for {}: {:?}",
                name,
                err
            );
            return false;
        }
    };

    let pc = loaded.entry().get() as usize;
    use blueos_loader::ImageMapping;
    let image_end = usize::try_from(loaded.executable_allocation().base().get())
        .ok()
        .and_then(|base| {
            usize::try_from(loaded.executable_allocation().len())
                .ok()
                .and_then(|len| base.checked_add(len))
        });
    let Some(image_end) = image_end else {
        log::warn!("init_user_app: image end overflow for {}", name);
        return false;
    };
    if aspace.initialize_brk(image_end).is_err() {
        log::warn!("init_user_app: could not initialize the break for {}", name);
        return false;
    }
    let argv = [name.as_bytes()];
    let sp = match crate::loader::startup::build_elf_user_stack(
        aspace,
        &loaded,
        &argv,
        &[],
        name.as_bytes(),
    ) {
        Ok(start) => start.sp(),
        Err(err) => {
            log::warn!("init_user_app: build_user_stack({}) failed: {}", name, err);
            return false;
        }
    };

    // Kernel-side stack for the user thread's saved context.
    let kstack = match crate::thread::Stack::from_size(stack_size) {
        Some(stack) => stack,
        None => {
            log::warn!("init_user_app: kernel stack allocation failed");
            return false;
        }
    };
    use crate::{scheduler, thread};
    let mut node = thread::Builder::user(pc, sp).set_stack(kstack).build();
    if !proc.add_thread(node.clone()) {
        thread::GlobalQueueVisitor::remove(&mut node);
        log::warn!("init_user_app: user thread already linked to a process");
        return false;
    }
    if let Err(state) = scheduler::queue_ready_thread(thread::IDLE, node.clone()) {
        proc.remove_thread(&mut node);
        thread::GlobalQueueVisitor::remove(&mut node);
        log::warn!("init_user_app: failed to queue the user thread: {}", state);
        return false;
    }
    let interpreter_base = loaded.interpreter_base();
    // Keep the startup mappings live until address-space ownership is available.
    core::mem::forget(loaded);
    log::info!(
        "init_user_app: spawned user process {} at pc={:#x} sp={:#x}",
        name,
        pc,
        sp
    );
    if let Some(base) = interpreter_base {
        log::info!(
            "init_user_app: starting ELF interpreter at pc={:#x} base={:#x}",
            pc,
            base.get()
        );
    }
    true
}
