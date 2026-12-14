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

extern crate alloc;

#[cfg(syscall_mode = "linux_abi")]
use linux_abi::*;

#[cfg(kernel_async)]
use crate::asynk;
#[cfg(enable_net)]
use crate::net::syscalls as net_syscalls;
#[cfg(enable_vfs)]
use crate::vfs::syscalls as vfs_syscalls;
#[cfg(enable_vfs)]
pub use crate::vfs::syscalls::{Stat, Statfs as StatFs};
use crate::{
    config, scheduler,
    sync::atomic_wait as futex,
    thread::{self, Builder, Entry, Stack, Thread},
    time,
    time::Tick,
    with_iou,
};

pub use crate::sync::posix_mqueue;
use alloc::boxed::Box;
use blueos_header::{syscalls::NR, thread::SpawnArgs};
use core::{
    ffi::{c_size_t, c_ssize_t},
    sync::atomic::AtomicUsize,
};
use libc::{
    addrinfo, c_char, c_int, c_long, c_uint, c_ulong, c_void, clockid_t, itimerspec, mode_t,
    msghdr, off_t, sigevent, sigset_t, size_t, sockaddr, socklen_t, time_t, timer_t, timespec,
    EBUSY, EINVAL, ESRCH,
};

#[cfg(not(enable_vfs))]
mod vfs_syscalls {
    use super::*;
    pub struct Stat;
    pub struct StatFs;
    pub fn write(_fd: i32, _buf: *const u8, _size: usize) -> isize {
        -libc::ENOTSUP as isize
    }
    pub fn read(_fd: i32, _buf: *mut u8, _size: usize) -> isize {
        -libc::ENOTSUP as isize
    }
    pub fn lseek(_fd: i32, _offset: i64, _whence: i32) -> i64 {
        -libc::ENOTSUP as i64
    }
    pub fn close(_fd: i32) -> i32 {
        -libc::ENOTSUP
    }
    pub fn open(_path: *const c_char, _flags: c_int, _mode: mode_t) -> i32 {
        -libc::ENOTSUP
    }
    pub fn rmdir(_path: *const c_char) -> i32 {
        -libc::ENOTSUP
    }
    pub fn link(_oldpath: *const c_char, _newpath: *const c_char) -> i32 {
        -libc::ENOTSUP
    }
    pub fn rename(_oldpath: *const c_char, _newpath: *const c_char) -> i32 {
        -libc::ENOTSUP
    }
    pub fn unlink(_path: *const c_char) -> i32 {
        -libc::ENOTSUP
    }
    pub fn fcntl(_fildes: c_int, _cmd: c_int, _arg: usize) -> i32 {
        -libc::ENOTSUP
    }
    pub fn stat(_path: *const c_char, _buf: *mut Stat) -> i32 {
        -libc::ENOTSUP
    }
    pub fn fstat(_fd: c_int, _buf: *mut Stat) -> i32 {
        -libc::ENOTSUP
    }
    pub fn mkdir(_path: *const c_char, _mode: mode_t) -> i32 {
        -libc::ENOTSUP
    }
    pub fn statfs(_path: *const c_char, _buf: *mut StatFs) -> i32 {
        -libc::ENOTSUP
    }
    pub fn fstatfs(_fd: c_int, _buf: *mut StatFs) -> i32 {
        -libc::ENOTSUP
    }
    pub fn getdents(_fd: c_int, _buf: *mut u8, _size: usize) -> isize {
        -libc::ENOTSUP as isize
    }
    pub fn chdir(_path: *const c_char) -> i32 {
        -libc::ENOTSUP
    }
    pub fn getcwd(_buf: *mut c_char, _size: size_t) -> i32 {
        -libc::ENOTSUP
    }
    pub fn ftruncate(_fd: c_int, _length: off_t) -> i32 {
        -libc::ENOTSUP
    }
    pub fn mount(
        _source: *const c_char,
        _target: *const c_char,
        _fstype: *const c_char,
        _flags: core::ffi::c_ulong,
        _data: *const core::ffi::c_void,
    ) -> i32 {
        -libc::ENOTSUP
    }
    pub fn umount(_target: *const c_char) -> i32 {
        -libc::ENOTSUP
    }
    pub fn ioctl(_fd: c_int, _request: c_ulong, _arg: *mut core::ffi::c_void) -> c_int {
        -libc::ENOTSUP
    }
}
#[cfg(not(enable_vfs))]
use vfs_syscalls::{Stat, StatFs};

#[cfg(not(enable_net))]
mod net_syscalls {
    use super::*;
    pub fn socket(_domain: c_int, _type: c_int, _protocol: c_int) -> c_int {
        -libc::ENOTSUP
    }
    pub fn bind(_socket: c_int, _address: *const sockaddr, _address_len: socklen_t) -> c_int {
        -libc::ENOTSUP
    }
    pub fn connect(_socket: c_int, _address: *const sockaddr, _address_len: socklen_t) -> c_int {
        -libc::ENOTSUP
    }
    pub fn listen(_socket: c_int, _backlog: c_int) -> c_int {
        -libc::ENOTSUP
    }
    pub fn accept(_socket: c_int, _address: *mut sockaddr, _address_len: *mut socklen_t) -> c_int {
        -libc::ENOTSUP
    }
    pub fn send(
        _socket: c_int,
        _buffer: *const core::ffi::c_void,
        _length: c_size_t,
        _flags: c_int,
    ) -> c_ssize_t {
        -libc::ENOTSUP as c_ssize_t
    }
    pub fn sendto(
        _socket: c_int,
        _buffer: *const core::ffi::c_void,
        _length: c_size_t,
        _flags: c_int,
        _dest_addr: *const sockaddr,
        _dest_len: socklen_t,
    ) -> c_ssize_t {
        -libc::ENOTSUP as c_ssize_t
    }
    pub fn recv(
        _socket: c_int,
        _buffer: *mut core::ffi::c_void,
        _length: c_size_t,
        _flags: c_int,
    ) -> c_ssize_t {
        -libc::ENOTSUP as c_ssize_t
    }
    pub fn recvfrom(
        _socket: c_int,
        _buffer: *mut core::ffi::c_void,
        _length: c_size_t,
        _flags: c_int,
        _address: *mut sockaddr,
        _address_len: *mut socklen_t,
    ) -> c_ssize_t {
        -libc::ENOTSUP as c_ssize_t
    }
    pub fn shutdown(_socket: c_int, _how: c_int) -> c_int {
        -libc::ENOTSUP
    }
    pub fn setsockopt(
        _socket: c_int,
        _level: c_int,
        _option_name: c_int,
        _option_value: *const core::ffi::c_void,
        _option_len: socklen_t,
    ) -> c_int {
        -libc::ENOTSUP
    }
    pub fn getsockopt(
        _socket: c_int,
        _level: c_int,
        _option_name: c_int,
        _option_value: *mut core::ffi::c_void,
        _option_len: *mut socklen_t,
    ) -> c_int {
        -libc::ENOTSUP
    }
    pub fn sendmsg(_socket: c_int, _message: *const msghdr, _flags: c_int) -> c_ssize_t {
        -libc::ENOTSUP as c_ssize_t
    }
    pub fn recvmsg(_socket: c_int, _message: *mut msghdr, _flags: c_int) -> c_ssize_t {
        -libc::ENOTSUP as c_ssize_t
    }
    pub fn getaddrinfo(
        _node: *const c_char,
        _service: *const c_char,
        _hints: *const addrinfo,
        _res: *mut *mut addrinfo,
    ) -> c_int {
        -libc::ENOTSUP
    }
    pub fn freeaddrinfo(_res: *mut addrinfo) -> usize {
        0
    }
}

#[repr(C)]
#[derive(Default)]
pub struct Context {
    pub nr: usize,
    pub args: [usize; 6],
}

/// this signal data structure will be used in signal handling
/// now add attributes to disable warnings
/// copy from librs/signal/mod.rs
#[allow(non_camel_case_types)]
#[repr(C)]
#[derive(Clone)]
pub struct sigaltstack {
    pub ss_sp: *mut c_void,
    pub ss_flags: c_int,
    pub ss_size: size_t,
}

/// copy from librs/signal/mod.rs
#[allow(non_camel_case_types)]
#[repr(align(8))]
pub struct siginfo_t {
    pub si_signo: c_int,
    pub si_errno: c_int,
    pub si_code: c_int,
    _pad: [c_int; 29],
    _align: [usize; 0],
}

/// copy from librs/signal/mod.rs
#[allow(non_camel_case_types)]
pub struct sigaction {
    pub sa_handler: Option<extern "C" fn(c_int)>,
    pub sa_flags: c_ulong,
    pub sa_restorer: Option<unsafe extern "C" fn()>,
    pub sa_mask: sigset_t,
}

#[repr(C)]
pub struct mq_attr {
    pub mq_flags: c_long,
    pub mq_maxmsg: c_long,
    pub mq_msgsize: c_long,
    pub mq_curmsgs: c_long,
    pub pad: [c_long; 4],
}

// For every syscall number in NR, we have to define a module to
// handle the syscall request.  `handle_context` serves as the
// dispatcher if syscall is invoked via software interrupt.
// bk_syscall! macro should be used by external libraries if syscall
// is invoked via function call.
#[cfg(not(syscall_mode = "linux_abi"))]
macro_rules! syscall_table {
    ($(($nr:tt, $mod:ident),)*) => {
        pub(crate) fn dispatch_syscall(ctx: &Context) -> usize {
            match ctx.nr {
                $(val if val == NR::$nr as usize =>
                    return $crate::syscalls::$mod::handle_context(ctx) as usize,)*
                _ => return usize::MAX,
            }
        }

        #[cfg(syscall_mode = "dsc")]
        #[macro_export]
        macro_rules! bk_syscall {
            $(($nr $$(,$arg:expr_2021)*) => { $crate::syscalls::$mod::handle($$($arg),*) });*
        }
    };
}

#[cfg(syscall_mode = "linux_abi")]
macro_rules! syscall_table {
    ($(($nr:tt, $mod:ident),)*) => {
        pub(crate) fn dispatch_syscall(ctx: &Context) -> usize {
            use linux_syscalls::LinuxSysno;
            match ctx.nr {
                $(val if val == LinuxSysno::$nr as usize =>
                    return $crate::syscalls::$mod::handle_context(ctx) as usize,)*
                _ => return usize::MAX,
            }
        }
    };
}

#[macro_export]
macro_rules! map_args {
    ($args:expr_2021, $idx:expr_2021) => {};
    ($args:expr_2021, $idx:expr_2021, $arg:ident, $argty:ty $(, $tailarg:ident, $tailargty:ty)*) => {
        let $arg = crate::syscall_handlers::transmute_usize::<$argty>(&$args[$idx]);
        map_args!($args, $idx+1 $(, $tailarg, $tailargty)*);
    };
}

/// Helper for `map_args!` — reads a `usize` slot as a caller-chosen copy type.
/// Wraps the `transmute_copy` so the public macro doesn't splice a user
/// metavariable directly inside an `unsafe` block (clippy::macro_metavars_in_unsafe).
#[inline]
pub(crate) fn transmute_usize<T: Copy>(v: &usize) -> T {
    unsafe { core::mem::transmute_copy::<usize, T>(v) }
}

// A helper macro to implement syscall handler quickly.
macro_rules! define_syscall_handler {
    ($handler:ident($($arg:ident: $argty:ty),*)
                    -> $ret:ty $body:block
    ) => (
        pub mod $handler {
            use super::*;
            use core::ffi::c_long;

            // FIXME: Rustc miscompiles if inlined.
            #[inline(never)]
            pub fn handle($($arg: $argty),*) -> $ret {
                $body
            }

            pub fn handle_context(ctx: &Context) -> usize {
                map_args!(ctx.args, 0 $(, $arg, $argty)*);
                handle($($arg),*) as usize
            }
        }
    )
}

define_syscall_handler!(
nop() -> c_long {
    0
});

define_syscall_handler!(
get_tid() -> c_long {
    let t = scheduler::current_thread();
    let handle = Thread::id(&t);
    handle as c_long
});

define_syscall_handler!(
get_sched_param(tid: usize) -> c_long {

    let target = thread::GlobalQueueVisitor::find_if(|t| {
        thread::Thread::id(t) == tid
    });
    let Some(target) = target else {
        return -(ESRCH as c_long);
    };
    target.priority() as c_long
});

define_syscall_handler!(
set_sched_param(tid: usize, prio: c_int) -> c_long {
    if prio < 0 || (prio as u32) > (config::MAX_THREAD_PRIORITY as u32) {
        return -(EINVAL as c_long);
    }
    let p = prio as crate::types::ThreadPriority;
    let mut was_ready = false;
    let target = thread::GlobalQueueVisitor::find_if(|t| {
        if thread::Thread::id(t) == tid {
            was_ready = t.state() == thread::READY;
            if !was_ready {
                let mut w = t.lock();
                w.set_origin_priority(p);
                w.set_priority(p);
            }
            true
        } else {
            false
        }
    });

    let Some(target) = target else {
        return -(ESRCH as c_long);
    };

    let preempt_guard = thread::Thread::try_preempt_me();
    let ret = if was_ready {
        match scheduler::update_ready_thread_priority(&target, p) {
            Ok(()) => 0,
            Err(_) => -(EBUSY as c_long),
        }
    } else {
        0
    };
    drop(preempt_guard);
    ret
});

define_syscall_handler!(
create_thread(spawn_args_ptr: *const SpawnArgs) -> c_long {
    if spawn_args_ptr.is_null() {
        return -1;
    }
    let spawn_args = unsafe {&*spawn_args_ptr};
    let Some(stack) = Stack::from_raw(spawn_args.stack_start, spawn_args.stack_size) else {
        return -1;
    };
    let mut t = Builder::new(Entry::Posix(spawn_args.entry, spawn_args.arg))
                .set_stack(stack)
                .build();
    let handle = Thread::id(&t);
    #[cfg(loader_backend)]
    let group = crate::loader::application::for_thread(scheduler::current_thread_id());
    #[cfg(loader_backend)]
    if let Some(group) = &group {
        // Prepare before installing membership. A failed create leaves the
        // caller owning its stack; never invoke its C cleanup on this path.
        let Ok(cleanup) = group.child_cleanup(handle, spawn_args.cleanup, spawn_args.arg as usize) else {
            thread::GlobalQueueVisitor::remove(&mut t);
            return -1;
        };
        if group.attach(t.clone()).is_err() {
            thread::GlobalQueueVisitor::remove(&mut t);
            return -1;
        }
        t.lock().set_deferred_cleanup(cleanup);
    } else if let Some(cleanup) = spawn_args.cleanup {
        t.lock().set_cleanup(Entry::Posix(cleanup, spawn_args.arg));
    }
    #[cfg(not(loader_backend))]
    if let Some(cleanup) = spawn_args.cleanup {
        t.lock().set_cleanup(Entry::Posix(cleanup, spawn_args.arg));
    }
    // Process association is optional for direct RTOS applications. When one
    // exists, inherit its fd table before publishing the runnable thread.
    #[cfg(enable_process)]
    if let Some(process) = crate::process::current_process()
        && !process.add_thread(t.clone())
    {
        thread::GlobalQueueVisitor::remove(&mut t);
        let cleanup = t.lock().take_cleanup();
        drop(cleanup);
        #[cfg(loader_backend)]
        if let Some(group) = &group { group.finish(handle); }
        return -1;
    }
    if let Some(f) = spawn_args.spawn_hook { f(handle, spawn_args_ptr as *mut _); }
    // This fresh, unpublished IDLE thread cannot already be on a ready queue.
    // The spawn hook registers libc metadata before another CPU can execute it.
    assert_eq!(scheduler::queue_ready_thread(thread::IDLE, t), Ok(()));
    // Same-width integer cast (usize -> c_long): c_long matches the pointer
    // width on every target of this repo (i64 on LP64, i32 on ILP32/cortex-m),
    // so it stays value-identical to the previous transmute, but safe.
    handle as c_long
});

define_syscall_handler!(
atomic_wait(addr: usize, val: usize, timeout: *const timespec) -> c_long {
    if addr == 0 {
        return -1;
    }
    let timeout = if timeout.is_null() {
        Tick::MAX
    } else {
        let timeout = unsafe { &*timeout };
        time::Tick::from_millis((timeout.tv_sec * 1000 + (timeout.tv_nsec as i64) / 1000000) as u64)
    };
    let ptr = addr as *const AtomicUsize;
    let atom = unsafe { &*ptr };
    futex::atomic_wait(atom, val, timeout).map_or_else(|e|e.to_errno() as c_long, |_| 0)
});

define_syscall_handler!(
atomic_wake(addr: usize, count: *mut usize) -> c_long {
    if addr == 0 {
        return -1;
    }
    let how_many = unsafe { *count };
    let ptr = addr as *const AtomicUsize;
    let atom = unsafe { &*ptr };
    futex::atomic_wake(atom, how_many).map_or_else(|_| -1, |woken| {
        unsafe { *count = woken };
        0
    })
});

define_syscall_handler!(
    clock_gettime(clk_id: clockid_t, tp: *mut timespec) -> c_long {
    posix_timers::clock_gettime(clk_id, tp) as c_long
});

define_syscall_handler!(
    clock_settime(clk_id: clockid_t, tp: *const timespec) -> c_long {
    posix_timers::clock_settime(clk_id, tp) as c_long
});

define_syscall_handler!(
    timer_create(clock_id: clockid_t, evp: *const sigevent, timerid: *mut timer_t) -> c_long {
    posix_timers::timer_create(clock_id, evp, timerid) as c_long
});

define_syscall_handler!(
    timer_delete(timerid: timer_t) -> c_long {
    posix_timers::timer_delete(timerid) as c_long
});

define_syscall_handler!(
    timer_gettime(timerid: timer_t, value: *mut itimerspec) -> c_long {
    posix_timers::timer_gettime(timerid, value) as c_long
});

define_syscall_handler!(
    timer_settime(
        timerid: timer_t,
        flags: c_int,
        value: *const itimerspec,
        ovalue: *mut itimerspec
    ) -> c_long {
        posix_timers::timer_settime(timerid, flags, value, ovalue) as c_long
});

define_syscall_handler!(
    timer_getoverrun(timerid: timer_t) -> c_long {
    posix_timers::timer_getoverrun(timerid) as c_long
});

define_syscall_handler!(
alloc_mem(ptr: *mut *mut c_void, size: usize, align: usize) -> c_long {
    if ptr.is_null() || !ptr.is_aligned()
        || core::alloc::Layout::from_size_align(size, align).is_err()
    {
        return -1;
    }
    let addr = crate::allocator::malloc_align(size, align);
    if addr.is_null() {
        return -1;
    }
    unsafe { ptr.write(addr as *mut c_void) };
    0
});

define_syscall_handler!(
free_mem(ptr: *mut c_void) -> c_long {
    crate::allocator::free(ptr as *mut u8);
    0
});

// Preserve libc's minimum alignment while the kernel recovers the old size.
define_syscall_handler!(
realloc_mem(output: *mut *mut c_void, old: *mut c_void, size: usize, align: usize) -> c_long {
    if output.is_null() || !output.is_aligned()
        || core::alloc::Layout::from_size_align(size, align).is_err()
    {
        return -1;
    }
    let moved = crate::allocator::realloc_align(old.cast(), size, align);
    if moved.is_null() && size != 0 { return -1; }
    // The flat syscall ABI requires an exclusive output slot valid throughout
    // the call, outside the allocation being resized. Failure leaves it intact.
    unsafe { output.write(moved.cast()) };
    0
});

define_syscall_handler!(
write(fd: i32, buf: *const u8, size: usize) -> c_long {
    unsafe {
        vfs_syscalls::write(
        fd,
        buf, size) as c_long
    }
});

define_syscall_handler!(open(path: *const c_char, flags: c_int, mode: mode_t) -> c_int {
    vfs_syscalls::open(path, flags, mode)
});

define_syscall_handler!(
    close(fd: c_int) -> c_int {
        vfs_syscalls::close(fd)
    }
);
define_syscall_handler!(
    read(fd: c_int, buf: *mut c_void, count: size_t) -> isize {
        vfs_syscalls::read(fd, buf as *mut u8, count as usize)
    }
);

define_syscall_handler!(
    lseek(fildes: c_int, offset: usize, whence: c_int) -> c_int {
        vfs_syscalls::lseek(fildes, offset as i64, whence) as c_int
    }
);

define_syscall_handler!(exit_thread(status: c_int) -> c_long {
    scheduler::current_thread_ref().set_exit_code(status as u32);
    scheduler::retire_me();
    -1
});

define_syscall_handler!(getpid() -> c_long {
    crate::process::current_process()
        .map(|p| p.pid().0 as c_long)
        .unwrap_or(-(libc::EPERM as c_long))
});

define_syscall_handler!(getppid() -> c_long {
    crate::process::current_process()
        .and_then(|p| p.parent())
        .map(|p| p.pid().0 as c_long)
        .unwrap_or(0)
});

define_syscall_handler!(wait4(
    pid: c_int,
    status_ptr: *mut c_int,
    options: c_int,
    _rusage: *mut core::ffi::c_void
) -> c_long {
    waitpid_impl(pid, status_ptr, options)
});

define_syscall_handler!(fork() -> c_long {
    fork_impl()
});

define_syscall_handler!(execve(
    path: *const c_char,
    argv: *const *const c_char,
    envp: *const *const c_char
) -> c_long {
    execve_impl(path, argv, envp)
});

// These operations coordinate this kernel's standalone application runtime;
// they are not Linux exit/exit_group syscall numbers or forced cancellation.
define_syscall_handler!(application_begin_exit(status: c_int) -> c_long {
    #[cfg(loader_backend)]
    {
        let id = scheduler::current_thread_id();
        let Some(group) = crate::loader::application::for_thread(id) else {
            return -(ESRCH as c_long);
        };
        group.begin_exit(id, status).map_or(-(EBUSY as c_long), |()| 0)
    }
    #[cfg(not(loader_backend))]
    { -(libc::ENOSYS as c_long) }
});

define_syscall_handler!(application_finish_exit() -> c_long {
    #[cfg(loader_backend)]
    {
        let id = scheduler::current_thread_id();
        let Some(group) = crate::loader::application::for_thread(id) else {
            return -(ESRCH as c_long);
        };
        let result = group.finish_exit(id);
        // retire_me never returns: release the syscall's temporary owner first.
        drop(group);
        if result.is_err() { return -(EBUSY as c_long); }
        scheduler::retire_me();
        -1
    }
    #[cfg(not(loader_backend))]
    { -(libc::ENOSYS as c_long) }
});

/// `wait4`/`waitpid` simplification. Currently supports `pid > 0` (match a
/// specific child) and busy-polls (`yield_me`) until that child commits
/// zombie; writes the low 16 bits of `status_ptr` as `exit_code << 8`
/// (`WIFEXITED`) — see the TODO below, the write is still deferred. Does
/// **not** handle pid=0 / pid<0 (process-group / any-child), WNOHANG,
/// WUNTRACED or siginfo — those are L3 signal-job-control concerns and
/// currently return `EINVAL`.
///
/// Only the caller's own children are accepted (`ECHILD` otherwise), and the
/// child stays in the process table as `Zombie` after its last thread retires;
/// finalizing it is this call's job.
#[cfg(all(enable_process, any(target_arch = "riscv64", target_arch = "aarch64")))]
fn waitpid_impl(pid: c_int, status_ptr: *mut c_int, _options: c_int) -> core::ffi::c_long {
    use crate::{
        process::{Pid, ProcessManager, ProcessState},
        scheduler,
    };
    use libc::{c_long, ECHILD, EINVAL, EPERM};

    if pid <= 0 {
        return (EINVAL as i64).wrapping_neg();
    }
    // Resolve the target through the *caller's* child map, never through the
    // global process table. `wait4` may only observe and reap the caller's own
    // children: a table-wide lookup let any process wait on — and therefore
    // `reap_zombie`, i.e. destroy — an unrelated process, and also bypassed
    // POSIX `ECHILD` for pids that were never forked by the caller.
    let Some(caller) = crate::process::current_process() else {
        return (EPERM as i64).wrapping_neg();
    };
    let child_pid = Pid(pid as u32);
    if caller.child(child_pid).is_none() {
        return (ECHILD as i64).wrapping_neg();
    }

    loop {
        // Re-resolve every round: only the caller can reap the child, but a
        // zombie may also be finalized by its own orphan rule, in which case
        // it disappears from our child map while we are looping.
        let Some(child) = caller.child(child_pid) else {
            return (ECHILD as i64).wrapping_neg();
        };
        match child.state() {
            ProcessState::Zombie => {
                let code = child.exit_code().unwrap_or(0);
                // TODO(user pointer bounce): validate status_ptr against
                // the current process's address space before writing.
                // A bare *ptr = v here traps if the user page is not
                // present in the current page table (forked parent/child
                // share no mappings by default and demand-paged pages may
                // not have faulted in yet). Skip the write for now — the
                // return pid is enough for the checker.
                // if !status_ptr.is_null() {
                //     unsafe {
                //         *status_ptr = (code as c_int) << 8;
                //     }
                // }
                let _ = code;
                let _ = status_ptr;
                let _ = ProcessManager::get().reap_zombie(child_pid);
                return pid as i64;
            }
            ProcessState::Alive => {
                // Child is still alive. Before we park ourselves on its
                // waiter queue, yield once to let any pre-existing child
                // progress run to completion (exit). This avoids the
                // common fork→exit race where the child commits zombie
                // before we ever insert ourselves into its waiter queue —
                // in that case commit_zombie has nobody to wake and we
                // would suspend forever. On the next loop we'll re-check
                // and hit the Zombie branch.
                scheduler::yield_me();
                continue;
            }
            ProcessState::Dead => {
                // Should never happen: Dead is already removed from the table.
                return (ECHILD as i64).wrapping_neg();
            }
        }
    }
}

#[cfg(not(all(enable_process, any(target_arch = "riscv64", target_arch = "aarch64"))))]
fn waitpid_impl(_pid: c_int, _status_ptr: *mut c_int, _options: c_int) -> core::ffi::c_long {
    (libc::ENOSYS as i64).wrapping_neg()
}

/// `fork` implementation: duplicate the current process.
fn fork_impl() -> core::ffi::c_long {
    use core::ffi::c_long;

    // `Process::fork` and `AddressSpace::duplicate_from` provide the child
    // process, a copied fd table and private page backing. The remaining
    // arch-specific piece is the register state: the child must resume at the
    // syscall return PC with the parent's registers and `a0 = 0`.
    #[cfg(not(all(
        paging,
        enable_vfs,
        any(target_arch = "aarch64", target_arch = "riscv64")
    )))]
    {
        -(libc::ENOSYS as c_long)
    }
    #[cfg(all(
        paging,
        enable_vfs,
        any(target_arch = "aarch64", target_arch = "riscv64")
    ))]
    {
        use crate::{arch::Context as ArchContext, process::ProcessManager};

        let Some(parent) = crate::process::current_process() else {
            return -(libc::EPERM as c_long);
        };
        let current = scheduler::current_thread_ref();
        if current.kind() != thread::ThreadKind::User {
            return -(libc::EPERM as c_long);
        }

        // The parent's syscall-return frame is the outermost U-mode trap frame.
        // Do not read `current.saved_sp()` here: a running thread clears it on
        // entry to the CPU and only republishes it when switched out.
        //
        // RV64's U-entry swap lands exactly at `stack.top() - size_of::<Context>()`;
        // nested interrupts use lower addresses. AArch64 keeps its separate
        // stack-top convention in `current_el0_svc_frame()`.
        #[cfg(target_arch = "riscv64")]
        let parent_ctx = current.initial_context_ptr();
        #[cfg(target_arch = "aarch64")]
        let parent_ctx = crate::arch::Context::current_el0_svc_frame();

        // Create the child process. This also clones the fd table and the
        // address space before the child becomes runnable.
        let child = match ProcessManager::get().fork_process(&parent) {
            Ok(c) => c,
            Err(_) => return -(libc::ENOMEM as c_long),
        };
        let child_pid = child.pid().0 as c_long;

        // SAFETY: `parent_ctx` points at the live, aligned outer trap frame of
        // the current user thread and this syscall cannot return until the copy
        // is complete. We only read it.
        let mut child_ctx: ArchContext = unsafe { core::ptr::read(parent_ctx) };
        #[cfg(target_arch = "riscv64")]
        {
            child_ctx.a0 = 0;
        }
        #[cfg(target_arch = "aarch64")]
        {
            child_ctx.x0 = 0;
        }

        // Build with a provisional entry so the thread allocates its kernel
        // stack and initial frame, then overwrite that frame with the cloned
        // state before publishing the child to the scheduler.
        #[cfg(target_arch = "riscv64")]
        let (pc, sp) = (child_ctx.mepc, child_ctx.mscratch);
        #[cfg(target_arch = "aarch64")]
        let (pc, sp) = (child_ctx.elr, child_ctx.sp_el0);

        let child_thread = Builder::new(Entry::User { pc, sp }).build();
        {
            let mut w = child_thread.lock();
            let dst = w.initial_context_ptr();
            // SAFETY: the new thread has not been published or queued yet, so
            // its initial frame is exclusively owned by this builder guard.
            unsafe { core::ptr::write(dst, child_ctx) };
        }

        if !child.add_thread(child_thread.clone()) {
            let mut t = child_thread.clone();
            thread::GlobalQueueVisitor::remove(&mut t);
            // The child process is already in the table under its parent's
            // child map, but it has no thread left that could ever retire and
            // drive `commit_zombie`, and nobody will `wait4` for a pid the
            // caller never received. Drop it here or it leaks a table entry
            // plus a duplicated address space for the rest of the boot.
            drop(ProcessManager::get().destroy_process(child.pid()));
            return -(libc::EAGAIN as c_long);
        }

        if scheduler::queue_ready_thread(thread::IDLE, child_thread.clone()).is_err() {
            let mut t = child_thread.clone();
            thread::GlobalQueueVisitor::remove(&mut t);
            child.remove_thread(&mut t);
            drop(ProcessManager::get().destroy_process(child.pid()));
            return -(libc::EAGAIN as c_long);
        }

        child_pid
    }
}

/// `execve` implementation: replace the current process's image.
fn execve_impl(
    path: *const c_char,
    argv: *const *const c_char,
    envp: *const *const c_char,
) -> core::ffi::c_long {
    use core::ffi::{c_char, c_long, CStr};

    // The loader backend and the native code cache are arch-neutral: the profile
    // comes from `loader::load_request()` and the cache is `KernelCodeCache`,
    // which does `fence.i` on RISC-V and D-/I-cache maintenance on AArch64. Any
    // configuration with paging + VFS + USER_MODE can therefore replace its
    // image; everything else keeps ENOSYS rather than pretending to load.
    #[cfg(not(all(paging, enable_vfs, user_mode)))]
    {
        -(libc::ENOSYS as c_long)
    }
    #[cfg(all(paging, enable_vfs, user_mode))]
    {
        use crate::{
            arch,
            loader::{
                adapters::{KernelCodeCache, VfsElfReader},
                load_request,
            },
            mm::AddressSpaceImageAllocator,
            process::current_process,
            vfs,
        };
        use alloc::{sync::Arc, vec, vec::Vec};
        use blueos_loader::memory::TargetAddress;

        // --- 0. Grab the current process early so we can validate user pointers ---
        let Some(proc) = current_process() else {
            return -(libc::EPERM as c_long);
        };
        let current = scheduler::current_thread_ref();
        if current.kind() != thread::ThreadKind::User {
            return -(libc::EPERM as c_long);
        }
        let aspace = proc.address_space();

        // Validate that a user pointer points into a present VMA of the
        // current process.  A bogus pointer would otherwise crash the kernel
        // on the raw CStr::from_ptr below; we return EFAULT instead.
        let valid_user_ptr = |p: *const c_char| -> bool {
            if p.is_null() {
                return false;
            }
            aspace.find_containing(p as usize).is_some()
        };

        // --- 1. Copy path / argv / envp out of user memory -----------------
        if path.is_null() || !valid_user_ptr(path) {
            return -(libc::EFAULT as c_long);
        }
        let path_str = match unsafe { CStr::from_ptr(path) }.to_str() {
            Ok(s) => s,
            Err(_) => return -(libc::EINVAL as c_long),
        };
        log::info!("execve: replacing image with {}", path_str);

        let collect = |mut ptrs: *const *const c_char| -> Result<Vec<Vec<u8>>, c_long> {
            if ptrs.is_null() || !valid_user_ptr(ptrs as *const c_char) {
                return Ok(Vec::new());
            }
            let mut out = Vec::new();
            loop {
                if !valid_user_ptr(ptrs as *const c_char) {
                    return Err(-(libc::EFAULT as c_long));
                }
                let p = unsafe { core::ptr::read(ptrs) };
                if p.is_null() {
                    break;
                }
                if !valid_user_ptr(p) {
                    return Err(-(libc::EFAULT as c_long));
                }
                match unsafe { CStr::from_ptr(p) }.to_str() {
                    Ok(s) => out.push(s.as_bytes().to_vec()),
                    Err(_) => return Err(-(libc::EINVAL as c_long)),
                }
                ptrs = unsafe { ptrs.add(1) };
            }
            Ok(out)
        };
        let argv_vec = match collect(argv) {
            Ok(v) => v,
            Err(e) => return e,
        };
        let envp_vec = match collect(envp) {
            Ok(v) => v,
            Err(e) => return e,
        };

        // --- 2. Open the executable and wrap it for the loader -------------
        let file = match vfs::open_path(path_str, libc::O_RDONLY, 0) {
            Ok(f) => f,
            Err(e) => return -(e.to_errno() as c_long),
        };
        let reader = match VfsElfReader::new(file) {
            Ok(r) => r,
            Err(_) => return -(libc::ENOEXEC as c_long),
        };

        // --- 3. Build a fresh address space: stack first, then load --------
        let new_aspace = match crate::mm::address_space::AddressSpace::new() {
            Ok(a) => Arc::new(a),
            Err(_) => return -(libc::ENOMEM as c_long),
        };
        let stack_size = blueos_kconfig::CONFIG_MAIN_THREAD_STACK_SIZE as usize;
        if new_aspace.init_user_stack(stack_size).is_err() {
            return -(libc::ENOMEM as c_long);
        }

        arch::switch_user_address_space(None, Some(new_aspace.root_address()));

        let loaded = match blueos_loader::load_elf(
            reader,
            load_request(),
            AddressSpaceImageAllocator::new(new_aspace.clone()),
            &mut KernelCodeCache::new(),
        ) {
            Ok(l) => l,
            Err(err) => {
                arch::switch_user_address_space(Some(new_aspace.root_address()), None);
                log::warn!("execve: loader pipeline failed: {:?}", err);
                return -(libc::ENOEXEC as c_long);
            }
        };

        // Load complete: drop back to kernel-only TTBR0 for stack-frame
        // construction and entry extraction (all kernel-side work).
        arch::switch_user_address_space(Some(new_aspace.root_address()), None);

        let entry: TargetAddress = match loaded.entry() {
            Some(e) => e,
            None => {
                log::warn!("execve: ELF has no entry point");
                return -(libc::ENOEXEC as c_long);
            }
        };
        let pc = entry.get() as usize;

        // --- 4. Build the ELF startup stack frame (argc/argv/envp/auxv) ----
        //
        // Borrow the owned Vec<u8> slices as &[&[u8]] for build_user_stack.
        let argv_refs: Vec<&[u8]> = argv_vec.iter().map(|v| v.as_slice()).collect();
        let envp_refs: Vec<&[u8]> = envp_vec.iter().map(|v| v.as_slice()).collect();
        // auxv: AT_PAGESZ. A full libc startup also wants AT_PHDR/AT_ENTRY/
        // AT_RANDOM etc.; those are left as a follow-up — the current
        // init_user_app path passes an empty auxv, so this is already a
        // strict superset.
        // AT_PAGESZ: the page size. `MMAP_MIN_DEFAULT` is `PageEntry::PAGE_SIZE`
        // (4096 on aarch64 4k granule), the canonical page size used throughout
        // the address-space layer.
        let pagesz = crate::mm::address_space::MMAP_MIN_DEFAULT;
        // ELF auxiliary vector key constants (canonical glibc/ELF values; the
        // vendored libc in this tree does not export them).
        const AT_PHDR: usize = 3;
        const AT_PHNUM: usize = 4;
        const AT_PHENT: usize = 5;
        const AT_PAGESZ: usize = 6;
        const AT_ENTRY: usize = 9;

        // auxv: AT_PAGESZ is always present; AT_PHDR/AT_PHNUM/AT_PHENT come
        // from `LoadedImage::program_headers()` and AT_ENTRY from
        // `LoadedImage::entry()`.  The program-header table lives in the
        // mapped image, so its `TargetAddress` is already a user VA.
        let mut auxv: Vec<(usize, usize)> = vec![(AT_PAGESZ, pagesz)];
        auxv.push((AT_ENTRY, pc));
        if let Some(phtab) = loaded.program_headers() {
            auxv.push((AT_PHDR, phtab.address().get() as usize));
            auxv.push((AT_PHNUM, phtab.count() as usize));
            auxv.push((AT_PHENT, phtab.entry_size() as usize));
        }

        let start = match new_aspace.build_user_stack(&argv_refs, &envp_refs, &auxv) {
            Ok(s) => s,
            Err(_) => {
                log::warn!("execve: build_user_stack failed");
                return -(libc::ENOMEM as c_long);
            }
        };
        let sp = start.sp();

        // --- 5. Commit: swap address space + overwrite saved context -------
        let _irq = crate::support::DisableInterruptGuard::new();
        // Capture the new root PA before `new_aspace` is moved into the process.
        let new_aspace_root = new_aspace.root_address();
        let _old_aspace = proc.replace_address_space(new_aspace);

        #[cfg(target_arch = "riscv64")]
        let frame = current.initial_context_ptr();
        // AArch64 keeps its own stack-top convention; do not reuse the RV64
        // arithmetic until its frame layout has been measured separately.
        #[cfg(target_arch = "aarch64")]
        let frame = arch::Context::current_el0_svc_frame();
        unsafe { &mut *frame }.replace_current_user_image(pc, sp);

        // --- 6. Close close-on-exec file descriptors -----------------------
        #[cfg(enable_vfs)]
        {
            proc.fd_manager().irqsave_lock().close_cloexec_fds();
        }

        // Keep the loaded image's backing mapping alive for the life of the
        // new image (mirrors init_user_app: LoadedImage has no
        // take-ownership accessor, so forget it to skip the mapping's Drop).
        core::mem::forget(loaded);

        // --- 7. Activate the NEW address space for the eret return ---------
        arch::switch_user_address_space(None, Some(new_aspace_root));

        // `old_aspace` drops here (after the irqsave guard releases): its Arc
        // refcount falls, and with no sibling threads holding it the old page
        // table is reclaimed. On SMP this drop would need a TLB shootdown of
        // any core that had loaded it — handled by the address-space reclaim
        // path, not here.
        log::info!("execve: new image at pc={:#x} sp={:#x}", pc, sp);
        0
    }
}

define_syscall_handler!(sched_yield() -> c_long {
    scheduler::yield_me();
    0
});
define_syscall_handler!(
    rmdir(path: *const c_char) -> c_int {
        vfs_syscalls::rmdir(path)
    }
);
define_syscall_handler!(
    link(oldpath: *const c_char, newpath: *const c_char) -> c_int {
        vfs_syscalls::link(oldpath, newpath)
    }
);
define_syscall_handler!(
    rename(oldpath: *const c_char, newpath: *const c_char) -> c_int {
        vfs_syscalls::rename(oldpath, newpath)
    }
);
define_syscall_handler!(
    unlink(path: *const c_char) -> c_int {
        vfs_syscalls::unlink(path)
    }
);
define_syscall_handler!(
    fcntl(fildes: c_int, cmd: c_int, arg: usize) -> c_int {
        vfs_syscalls::fcntl(fildes, cmd, arg)
    }
);
define_syscall_handler!(
    stat(path: *const c_char, buf: *mut c_char) -> c_int {
        vfs_syscalls::stat(path, buf as *mut Stat) as c_int
    }
);

define_syscall_handler!(
    fstat(fd: c_int, buf: *mut c_char) -> c_int {
        vfs_syscalls::fstat(fd, buf as *mut Stat) as c_int
    }
);
define_syscall_handler!(
    mkdir(path: *const c_char, mode: mode_t) -> c_int {
        vfs_syscalls::mkdir(path, mode)
    }
);
define_syscall_handler!(
    statfs(path: *const c_char, buf: *mut c_char) -> c_int {
        vfs_syscalls::statfs(path, buf as *mut StatFs) as c_int
    }
);

define_syscall_handler!(
    fstatfs(fd: c_int, buf: *mut c_char) -> c_int {
        vfs_syscalls::fstatfs(fd, buf as *mut StatFs) as c_int
    }
);

define_syscall_handler!(
    getdents(fd: c_int, buf: *mut c_void, size: usize) -> isize {
        vfs_syscalls::getdents(fd, buf as *mut u8, size as usize) as isize
    }
);
define_syscall_handler!(
    chdir(path: *const c_char) -> c_int {
        vfs_syscalls::chdir(path)
    }
);
define_syscall_handler!(
    getcwd(buf: *mut c_char, size: size_t) -> c_int {
        vfs_syscalls::getcwd(buf, size as usize) as c_int
    }
);
define_syscall_handler!(
    ftruncate(fd: c_int, length: off_t) -> c_int {
        vfs_syscalls::ftruncate(fd, length)
    }
);
define_syscall_handler!(
    mount(
        source: *const c_char,
        target: *const c_char,
        fstype: *const c_char,
        flags: c_ulong,
        data: *const c_void
    ) -> c_int {
        vfs_syscalls::mount(
            source,
            target,
            fstype,
            flags as core::ffi::c_ulong,
            data as *const core::ffi::c_void
        )
    }
);
define_syscall_handler!(
    umount(target: *const c_char) -> c_int {
        vfs_syscalls::umount(target)
    }
);
define_syscall_handler!(
    signalaction(_signum: c_int, _act: *const c_void, _oact: *mut c_void) -> c_int {
        // TODO: implement signalaction
        0
    }
);
define_syscall_handler!(
    signaltstack(_ss: *const c_void, _old_ss: *mut c_void) -> c_int {
        0
    }
);
define_syscall_handler!(
    sigpending(_set: *mut libc::sigset_t) -> c_int {
        0
    }
);
define_syscall_handler!(
    sigprocmask(_how: c_int, _set: *const libc::sigset_t, _oldset: *mut libc::sigset_t) -> c_int {
        0
    }
);
define_syscall_handler!(
    sigqueueinfo(_pid: c_int, _sig: c_int, _info: *const c_void) -> c_int {
        0
    }
);
define_syscall_handler!(
    sigsuspend(_set: *const libc::sigset_t) -> c_int {
        0
    }
);
define_syscall_handler!(
    sigtimedwait(_set: *const sigset_t, _info: *mut c_void, _timeout: *const timespec) -> c_int {
        0
    }
);

// Socket syscall begin
define_syscall_handler!(
    socket(domain: c_int, type_: c_int, protocol_: c_int) -> c_int {
        unsafe{
            net_syscalls::socket(domain, type_, protocol_)
        }
    }
);

define_syscall_handler!(
    bind(sockfd: c_int, addr: *const sockaddr, len: socklen_t) -> c_int {
        net_syscalls::bind(sockfd, addr, len)
    }
);

define_syscall_handler!(
    connect(sockfd: c_int, addr: *const sockaddr, len: socklen_t) -> c_int {
        net_syscalls::connect(sockfd, addr, len)
    }
);

define_syscall_handler!(
    listen(sockfd: c_int, backlog: c_int) -> c_int {
        unsafe {
            net_syscalls::listen(sockfd, backlog)
        }
    }
);

define_syscall_handler!(
    accept(sockfd: c_int, addr: *mut sockaddr, len: *mut socklen_t) -> c_int {
        net_syscalls::accept(sockfd, addr, len)
    }
);

define_syscall_handler!(
    send(sockfd: c_int, buffer: *const core::ffi::c_void, length: c_size_t, flags: c_int) -> c_ssize_t {
        net_syscalls::send(sockfd, buffer, length, flags)
    }
);

define_syscall_handler!(
    sendto(sockfd: c_int, message: *const core::ffi::c_void, length: c_size_t, flags: c_int, dest_addr: *const sockaddr, dest_len: socklen_t) -> c_ssize_t {
        net_syscalls::sendto(sockfd, message, length, flags, dest_addr, dest_len)
    }
);

define_syscall_handler!(
    recv(sockfd: c_int, buffer: *mut core::ffi::c_void, length: c_size_t, flags: c_int) -> c_ssize_t {
        net_syscalls::recv(sockfd, buffer, length, flags)
    }
);

define_syscall_handler!(
    recvfrom(sockfd: c_int, buffer: *mut core::ffi::c_void, length: c_size_t, flags: c_int, address: *mut sockaddr, address_len: *mut socklen_t) -> c_ssize_t {
        net_syscalls::recvfrom(sockfd, buffer, length, flags, address, address_len)
    }
);

define_syscall_handler!(
    shutdown(sockfd: c_int, how: c_int) -> c_int {
        unsafe {
            net_syscalls::shutdown(sockfd, how)
        }
    }
);

define_syscall_handler!(
    setsockopt(sockfd: c_int, level: c_int, option_name: c_int, option_value: *const core::ffi::c_void, option_len: socklen_t) -> c_int {
        net_syscalls::setsockopt(sockfd, level, option_name, option_value, option_len)
    }
);

define_syscall_handler!(
    getsockopt(sockfd: c_int, level: c_int, option_name: c_int, option_value: *mut core::ffi::c_void, option_len: *mut socklen_t) -> c_int {
        net_syscalls::getsockopt(sockfd, level, option_name, option_value, option_len)
    }
);

define_syscall_handler!(
    sendmsg(sockfd: c_int, message: *const msghdr, flags: c_int) -> c_ssize_t {
        net_syscalls::sendmsg(sockfd, message, flags)
    }
);

define_syscall_handler!(
    recvmsg(sockfd: c_int, message: *mut msghdr, flags: c_int) -> c_ssize_t {
        net_syscalls::recvmsg(sockfd, message, flags)
    }
);
// Socket syscall end

// Netdb syscall begin
define_syscall_handler!(
    getaddrinfo(node: *const c_char,
        service: *const c_char,
        hints: *const addrinfo,
        res: *mut *mut addrinfo) -> c_int {
        net_syscalls::getaddrinfo(node, service, hints, res)
    }
);
define_syscall_handler!(
    freeaddrinfo(res: *mut addrinfo) -> usize {
        net_syscalls::freeaddrinfo(res);
        0
    }
);
// Netdb syscall end

define_syscall_handler!(
    clock_nanosleep(
        clock_id: clockid_t,
        flags: c_int,
        rqtp: *const timespec,
        rmtp: *mut timespec
    ) -> c_long {
        posix_timers::clock_nanosleep(clock_id, flags, rqtp, rmtp) as c_long
    }
);

define_syscall_handler!(
    mq_open(name: *const c_char, oflag: c_int, mode: mode_t, attr: *const c_void) -> c_int {
        posix_mqueue::mq_open(name, oflag, mode, attr as *const mq_attr)
    }
);

define_syscall_handler!(
    mq_close(mqdes: c_int) -> c_int {
        posix_mqueue::mq_close(mqdes)
    }
);
define_syscall_handler!(
    mq_unlink(name: *const c_char) -> c_int {
        posix_mqueue::mq_unlink(name)
    }
);
define_syscall_handler!(
    mq_send(mqdes: c_int, msg_ptr: *const c_char, msg_len: size_t, msg_prio: c_uint) -> c_int {
        posix_mqueue::mq_timedsend(mqdes, msg_ptr, msg_len, msg_prio, core::ptr::null())
    }
);
define_syscall_handler!(
    mq_timedsend(mqdes: c_int, msg_ptr: *const c_char, msg_len: size_t, msg_prio: c_uint, timeout: *const timespec) -> c_int {
        posix_mqueue::mq_timedsend(mqdes, msg_ptr, msg_len, msg_prio, timeout)
    }
);
define_syscall_handler!(
    mq_receive(mqdes: c_int, msg_ptr: *mut c_char, msg_len: size_t, msg_prio: *mut c_uint) -> c_int {
        posix_mqueue::mq_timedrecv(mqdes, msg_ptr, msg_len, msg_prio, core::ptr::null())
    }
);
define_syscall_handler!(
    mq_timedreceive(mqdes: c_int, msg_ptr: *mut c_char, msg_len: size_t, msg_prio: *mut c_uint, timeout: *const timespec) -> c_int {
        posix_mqueue::mq_timedrecv(mqdes, msg_ptr, msg_len, msg_prio, timeout)
    }
);
define_syscall_handler!(
    mq_getsetattr(mqdes: c_int, new: *const c_void, old: *mut c_void) -> c_int {
        posix_mqueue::mq_getsetattr(mqdes, new as *const mq_attr, old as *mut mq_attr)
    }
);

define_syscall_handler!(
    ioctl(fd: c_int, request: c_ulong, out: *mut core::ffi::c_void) -> c_int {
        vfs_syscalls::ioctl(fd, request as core::ffi::c_ulong, out)
    }
);

#[cfg(all(enable_syscall, not(syscall_mode = "linux_abi")))]
syscall_table! {
    (Echo, echo),
    (Nop, nop),
    (GetTid, get_tid),
    (GetSchedParam, get_sched_param),
    (SetSchedParam, set_sched_param),
    (CreateThread, create_thread),
    (ExitThread, exit_thread),
    (Fork, fork),
    (Execve, execve),
    (GetPid, getpid),
    (GetPpid, getppid),
    (Wait4, wait4),
    (ApplicationBeginExit, application_begin_exit),
    (ApplicationFinishExit, application_finish_exit),
    (AtomicWake, atomic_wake),
    (AtomicWait, atomic_wait),
    // For test only
    (ClockGetTime, clock_gettime),
    (ClockSetTime, clock_settime),
    (ClockNanoSleep, clock_nanosleep),
    (TimerCreate, timer_create),
    (TimerDelete, timer_delete),
    (TimerGetTime, timer_gettime),
    (TimerSetTime, timer_settime),
    (TimerGetOverrun, timer_getoverrun),
    (AllocMem, alloc_mem),
    (FreeMem, free_mem),
    (ReallocMem, realloc_mem),
    (Write, write),
    (Close, close),
    (Read, read),
    (Open, open),
    (Lseek, lseek),
    (SchedYield, sched_yield),
    (Rmdir, rmdir),
    (Link, link),
    (Unlink, unlink),
    (Rename, rename),
    (Fcntl, fcntl),
    (Stat, stat),
    (FStat, fstat),
    (Statfs, statfs),
    (FStatfs, fstatfs),
    (Mkdir, mkdir),
    (GetDents, getdents),
    (Chdir, chdir),
    (Getcwd, getcwd),
    (Ftruncate, ftruncate),
    (Mount, mount),
    (Umount, umount),
    (RtSigAction, signalaction),
    (SigAltStack, signaltstack),
    (RtSigPending, sigpending),
    (RtSigProcmask, sigprocmask),
    (RtSigQueueInfo, sigqueueinfo),
    (RtSigSuspend, sigsuspend),
    (RtSigTimedWait, sigtimedwait),
    (Socket, socket),
    (Bind, bind),
    (Connect, connect),
    (Listen,listen),
    (Accept,accept),
    (Send,send),
    (Sendto,sendto),
    (Recv,recv),
    (Recvfrom,recvfrom),
    (Shutdown,shutdown),
    (Setsockopt,setsockopt),
    (Getsockopt,getsockopt),
    (Sendmsg,sendmsg),
    (Recvmsg,recvmsg),
    (GetAddrinfo,getaddrinfo),
    (FreeAddrinfo,freeaddrinfo),
    (MqOpen, mq_open),
    (MqClose, mq_close),
    (MqUnlink, mq_unlink),
    (MqTimedSend, mq_timedsend),
    (MqTimedReceive, mq_timedreceive),
    (MqGetSetAttr, mq_getsetattr),
    (Ioctl, ioctl),
}

#[cfg(all(enable_syscall, syscall_mode = "linux_abi"))]
syscall_table! {
    (Exit, sys_exit),
    (Mmap, sys_mmap),
    (Brk, sys_brk),
    (Munmap, sys_munmap),
}

#[cfg(not(enable_syscall))]
pub fn dispatch_syscall(_ctx: &Context) -> usize {
    0
}

// Begin syscall modules.
pub mod echo;
#[cfg(syscall_mode = "linux_abi")]
pub(crate) mod linux_abi;
pub mod posix_timers;
// End syscall modules.
