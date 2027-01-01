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
//
// This code is based on relibc (original license follows):
// https://github.com/redox-os/relibc/blob/master/LICENSE
// standard MIT license

#![deny(unsafe_op_in_unsafe_fn)]
use crate::{
    c_str::CStr,
    errno::{SysCallFailed, ERRNO},
    syscall::{Sys, Syscall},
};

use blueos_header::syscalls::NR::{Fcntl, Open};
use blueos_scal::bk_syscall;
use libc::{
    c_char, c_int, c_long, c_void, mode_t, F_DUPFD, F_GETLK, F_SETFD, F_SETFL, F_SETLK, F_SETLKW,
    O_CREAT, O_TRUNC, O_WRONLY,
};

#[unsafe(no_mangle)]
pub unsafe extern "C" fn creat(path: *const c_char, mode: mode_t) -> c_int {
    unsafe { open(path, O_WRONLY | O_CREAT | O_TRUNC, mode) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn fcntl(fildes: c_int, cmd: c_int, mut __valist: ...) -> c_int {
    // The type of the third argument depends on the command.
    let arg = match cmd {
        F_DUPFD | F_SETFD | F_SETFL => unsafe { __valist.arg::<c_int>() as usize },
        F_SETLK | F_SETLKW | F_GETLK => unsafe { __valist.arg::<*mut c_void>() as usize },
        _ => 0,
    };

    Sys::fcntl(fildes, cmd, arg)
        .map(|e| e as c_int)
        .syscall_failed()
}

// https://pubs.opengroup.org/onlinepubs/9799919799/functions/open.html
#[unsafe(no_mangle)]
pub unsafe extern "C" fn open(path: *const c_char, oflag: c_int, mut __valist: ...) -> c_int {
    let mode = if oflag & O_CREAT == O_CREAT {
        // SAFETY: The caller must ensure that the mode is valid.
        // We assume that the caller has passed a valid mode_t value.
        // The actual value of mode is extracted from the variadic arguments.

        unsafe { __valist.arg::<mode_t>() }
    } else {
        0
    };
    // open syscall result not mapped in blueos or other os
    // just simply convert the result
    let fd = bk_syscall!(Open, path, oflag, mode) as c_int;
    if fd < 0 {
        ERRNO.set(-fd);
        return -1;
    }
    fd
}

#[cfg(all(test, enable_vfs))]
mod tests {
    use super::{fcntl, open};
    use blueos_test_macro::test;
    use libc::{c_int, mode_t, FD_CLOEXEC, F_DUPFD, F_GETFD, F_SETFD, O_CREAT, O_RDWR};

    #[test]
    fn check_fcntl_int_argument() {
        let file = unsafe { open(c"/fcntl_test".as_ptr(), O_CREAT | O_RDWR, 0o644 as mode_t) };
        assert!(file >= 0);
        let fd = unsafe { fcntl(file, F_DUPFD, 10 as c_int) };
        assert!(fd >= 10);
        assert_eq!(unsafe { fcntl(fd, F_SETFD, FD_CLOEXEC) }, 0);
        assert_eq!(unsafe { fcntl(fd, F_GETFD) }, FD_CLOEXEC);
        assert_eq!(crate::unistd::close(fd), 0);
        assert_eq!(crate::unistd::close(file), 0);
        assert_eq!(unsafe { crate::unistd::unlink(c"/fcntl_test".as_ptr()) }, 0);
    }
}
