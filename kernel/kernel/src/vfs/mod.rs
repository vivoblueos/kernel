// Copyright (c) 2025 vivo Mobile Communication Co., Ltd.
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
    error::Error,
    vfs::{
        fs::FileSystem,
        inode_mode::{InodeFileType, InodeMode},
        mount::get_mount_manager,
        tmpfs::TmpFileSystem,
    },
};
use log::debug;

mod dcache;
mod devfs;
pub mod dirent;
#[cfg(rootfs_ext4)]
mod ext4;
#[cfg(fatfs)]
mod fatfs;
pub mod fd_manager;
mod file;
mod fs;
mod inode;
mod inode_mode;
mod mount;
mod path;
#[cfg(procfs)]
mod procfs;
#[cfg(procfs)]
pub use procfs::{trace_thread_close, trace_thread_create};
mod root;
#[cfg(enable_net)]
mod sockfs;
pub mod syscalls;
mod tmpfs;
mod utils;
use alloc::string::String;
pub(crate) use dcache::Dcache;
pub use file::{AccessMode, File, FileOps};
#[cfg(enable_process)]
pub(crate) use path::default_process_fs;
pub use path::open_path;
#[cfg(enable_net)]
pub use sockfs::{alloc_sock_fd, free_sock_fd, get_sock_by_fd, sock_attach_to_fd};

#[cfg(fatfs)]
fn should_skip_fatfs_mount(policy: crate::boards::BlockStoragePolicy, error: Error) -> bool {
    policy.allows_missing() && error == crate::error::code::ENODEV
}

fn ensure_mount_directory(parent: &alloc::sync::Arc<Dcache>, name: &str) -> Result<(), Error> {
    match parent.lookup(name) {
        Ok(entry) if entry.type_() == InodeFileType::Directory => Ok(()),
        Ok(_) => Err(crate::error::code::ENOTDIR),
        Err(error) if error == crate::error::code::ENOENT => {
            parent.new_child(
                name,
                InodeFileType::Directory,
                InodeMode::from(0o555),
                || None,
            )?;
            Ok(())
        }
        Err(error) => Err(error),
    }
}

/// Initialize the virtual file system
pub fn vfs_init() -> Result<(), Error> {
    debug!("Initializing VFS...");
    root::init()?;
    let cwd = root::get_root_dir().clone();

    // /dev is a temporary filesystem
    let dev_name = String::from("dev");
    let devfs = TmpFileSystem::new();
    // create the directory /dev
    ensure_mount_directory(&cwd, dev_name.as_str())?;
    let devfs_mount_point = Dcache::new(devfs.root_inode(), dev_name, cwd.get_weak_ref());
    devfs_mount_point.mount(devfs)?;
    debug!("Mounted devfs at '/dev'");
    devfs::init(devfs_mount_point.clone())?;

    #[cfg(not(enable_process))]
    fd_manager::SHARED_FDS.try_call_once(|| -> Result<_, Error> {
        let mut table = fd_manager::FdManager::new();
        table.init_stdio()?;
        Ok(crate::sync::SpinLock::new(table))
    })?;

    #[cfg(fatfs)]
    {
        use crate::{
            boards::{BLOCK_STORAGE_DEVICE_NAME, BLOCK_STORAGE_MOUNT_POINT, BLOCK_STORAGE_POLICY},
            vfs::{fatfs::FatFileSystem, fs::FileSystem},
        };
        use alloc::string::String;

        debug!("init fatfs");
        match FatFileSystem::new(BLOCK_STORAGE_DEVICE_NAME) {
            Ok(fatfs) => {
                let fat_name = String::from(BLOCK_STORAGE_MOUNT_POINT);
                ensure_mount_directory(&cwd, fat_name.as_str())?;
                let fatfs_mount_point =
                    Dcache::new(fatfs.root_inode(), fat_name, cwd.get_weak_ref());
                fatfs_mount_point.mount(fatfs)?;
                debug!("Mounted fatfs at '/{}'", BLOCK_STORAGE_MOUNT_POINT);
            }
            Err(error) if should_skip_fatfs_mount(BLOCK_STORAGE_POLICY, error) => {}
            Err(error) => return Err(error),
        }
    }

    #[cfg(procfs)]
    {
        let proc_name = String::from("proc");
        let procfs = procfs::get_procfs();
        ensure_mount_directory(&cwd, proc_name.as_str())?;
        let procfs_mount_point = Dcache::new(procfs.root_inode(), proc_name, cwd.get_weak_ref());
        procfs_mount_point.mount(procfs.clone())?;
        debug!("Mounted procfs at '/proc'");
    }

    debug!("VFS initialized successfully");
    Ok(())
}
