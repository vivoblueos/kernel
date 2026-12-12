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

//! vfs_fd.rs

use crate::{
    error::{code, Error},
    vfs::{
        file::{FileOps, OpenFlags},
        path,
    },
};
use alloc::{sync::Arc, vec, vec::Vec};
use core::ffi::c_int;
use log::warn;

#[cfg(not(enable_process))]
pub(super) static SHARED_FDS: spin::Once<crate::sync::SpinLock<FdManager>> = spin::Once::new();

/// Standard file descriptors
pub const STDIN_FILENO: c_int = 0;
pub const STDOUT_FILENO: c_int = 1;
pub const STDERR_FILENO: c_int = 2;
/// First available file descriptor
pub const FIRST_FD: usize = 3;

/// Per-process upper bound on open file descriptors.
/// Bounds the fd table that user space can grow via `F_DUPFD`.
pub const MAX_FD: usize = 1024;

/// File descriptor manager
#[derive(Clone)]
pub struct FdManager {
    /// File descriptor table
    fds: Vec<Option<Arc<dyn FileOps>>>,
    /// Next available file descriptor
    next_fd: usize,
}

impl FdManager {
    /// Create new file descriptor manager
    pub fn new() -> Self {
        Self {
            fds: vec![None; FIRST_FD + 1],
            next_fd: FIRST_FD,
        }
    }

    pub fn init_stdio(&mut self) -> Result<(), Error> {
        let stdin = path::open_path("/dev/console", libc::O_RDONLY, 0o666)?;
        let stdout = path::open_path("/dev/console", libc::O_WRONLY, 0o666)?;
        let stderr = path::open_path("/dev/console", libc::O_WRONLY, 0o666)?;

        self.fds[STDIN_FILENO as usize] = Some(Arc::new(stdin));
        self.fds[STDOUT_FILENO as usize] = Some(Arc::new(stdout));
        self.fds[STDERR_FILENO as usize] = Some(Arc::new(stderr));

        Ok(())
    }

    /// Allocate new file descriptor
    pub fn alloc_fd(&mut self, file: Arc<dyn FileOps>) -> c_int {
        let fd = self.next_fd;
        self.fds[fd] = Some(file);
        self.update_next_fd(fd);
        fd as c_int
    }

    /// Validate and normalize the `minfd` argument of `F_DUPFD`.
    ///
    /// A negative `minfd` would wrap when cast to `usize`; a value at or above
    /// `MAX_FD` would grow the fd table without bound. POSIX/Linux report
    /// `EINVAL` for both cases.
    fn resolve_minfd(minfd: c_int) -> Result<usize, Error> {
        if minfd < 0 || (minfd as usize) >= MAX_FD {
            return Err(code::EINVAL);
        }
        Ok(core::cmp::max(minfd as usize, FIRST_FD))
    }

    /// Duplicate file descriptor
    pub fn dup_fd(&mut self, fd: c_int, minfd: c_int, close_on_exec: bool) -> Result<c_int, Error> {
        let Some(file) = self.get_file_ops(fd) else {
            return Err(code::EBADF);
        };

        let mut new_fd = Self::resolve_minfd(minfd)?;
        // find minfd
        let len = self.fds.len();
        while new_fd < len && self.fds[new_fd].is_some() {
            new_fd += 1;
        }
        if new_fd >= len {
            // add capacity by std Vec, so we just +1
            self.fds.resize(new_fd + 1, None);
        }

        // do dup
        let file2 = file.dup(close_on_exec)?;
        self.fds[new_fd] = Some(file2);
        self.update_next_fd(new_fd);
        Ok(new_fd as c_int)
    }

    /// Free file descriptor
    pub fn free_fd(&mut self, fd: c_int) -> Result<(), Error> {
        // close stdio is allowed
        if fd as usize >= self.fds.len() {
            warn!("[fd] free_fd: Invalid fd: {}", fd);
            return Err(code::EBADF);
        }

        if self.fds[fd as usize].is_none() {
            warn!("[fd] free_fd: Fd {} not in use", fd);
            return Err(code::EBADF);
        }

        self.fds[fd as usize] = None;
        Ok(())
    }

    /// Get file operation
    pub fn get_file_ops(&self, fd: c_int) -> Option<Arc<dyn FileOps>> {
        if fd < 0 || fd as usize >= self.fds.len() {
            warn!("[fd] get_file_ops: Invalid fd: {}", fd);
            return None;
        }

        match self.fds[fd as usize].as_ref() {
            Some(file) => Some(file.clone()),
            None => {
                warn!("[fd] get_file_ops: Fd {} not found", fd);
                None
            }
        }
    }

    /// Check if file descriptor is valid
    pub fn is_valid_fd(&self, fd: c_int) -> bool {
        fd >= 0 && (fd as usize) < self.fds.len() && self.fds[fd as usize].is_some()
    }

    /// Get current number of allocated file descriptors
    pub fn count(&self) -> usize {
        self.fds.iter().filter(|fd| fd.is_some()).count()
    }

    /// Close every file descriptor marked `FD_CLOEXEC` (`O_CLOEXEC`).
    pub fn close_cloexec_fds(&mut self) {
        for slot in self.fds.iter_mut() {
            if let Some(ops) = slot.as_ref()
                && ops
                    .flags()
                    .contains(OpenFlags::O_CLOEXEC)
                    .then(|| ops.close())
                    .is_some()
            {
                *slot = None;
            }
        }
        // `next_fd` may now point past freed slots; recompute to the lowest
        // free slot so subsequent `alloc_fd` reuses them.
        self.next_fd = self
            .fds
            .iter()
            .enumerate()
            .skip(FIRST_FD)
            .find(|(_, s)| s.is_none())
            .map(|(i, _)| i)
            .unwrap_or(self.fds.len());
        if self.next_fd >= self.fds.len() {
            self.fds.resize(self.next_fd + 1, None);
        }
    }

    fn update_next_fd(&mut self, new_fd: usize) {
        let fds_len = self.fds.len();
        // First try: find free fd from new_fd+1 to end
        let next_fd = (new_fd + 1..fds_len)
            .find(|&fd| self.fds[fd].is_none())
            .unwrap_or_else(|| {
                // Second try: find free fd from start to new_fd
                (FIRST_FD..new_fd)
                    .find(|&fd| self.fds[fd].is_none())
                    .unwrap_or(fds_len) // If still not found, use fds_len
            });

        // Extend array if needed
        if next_fd >= fds_len {
            self.fds.resize(next_fd + 1, None);
        }

        self.next_fd = next_fd;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blueos_test_macro::test;

    #[test]
    fn test_resolve_minfd_accepts_valid() {
        assert_eq!(FdManager::resolve_minfd(10), Ok(10));
        assert_eq!(FdManager::resolve_minfd(0), Ok(FIRST_FD));
    }

    #[test]
    fn test_resolve_minfd_rejects_negative() {
        assert_eq!(FdManager::resolve_minfd(-1), Err(code::EINVAL));
        assert_eq!(FdManager::resolve_minfd(c_int::MIN), Err(code::EINVAL));
    }

    #[test]
    fn test_resolve_minfd_rejects_oversized() {
        assert_eq!(FdManager::resolve_minfd(MAX_FD as c_int), Err(code::EINVAL));
        assert_eq!(FdManager::resolve_minfd(c_int::MAX), Err(code::EINVAL));
    }
}
