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

use super::*;
use crate::vfs::{fs::FileSystem, inode::InodeOps, inode_mode::InodeMode, tmpfs::TmpFileSystem};
use blueos_test_macro::test;

fn tmp_file(data: &[u8], access: AccessMode) -> (Arc<TmpFileSystem>, File) {
    let fs = TmpFileSystem::new();
    let inode = fs
        .root_inode()
        .create(
            "positional",
            InodeFileType::Regular,
            InodeMode::from_bits_truncate(0o600),
        )
        .unwrap();
    assert_eq!(inode.write_at(0, data, false).unwrap(), data.len());
    let file = File::new(Dcache::new_root(inode), access, OpenFlags::empty()).unwrap();
    (fs, file)
}

// Keep real tmpfs attributes, but control reads to exercise short I/O and errors.
struct ReadInode<R> {
    inner: Arc<dyn InodeOps>,
    read: R,
}

impl<R> InodeOps for ReadInode<R>
where
    R: Fn(usize, &mut [u8], bool) -> Result<usize, Error> + Send + Sync + 'static,
{
    fn read_at(&self, offset: usize, dst: &mut [u8], nonblock: bool) -> Result<usize, Error> {
        (self.read)(offset, dst, nonblock)
    }

    delegate! {
        to self.inner {
            fn fs(&self) -> Option<Arc<dyn FileSystem>>;
            fn ino(&self) -> InodeNo;
            fn type_(&self) -> InodeFileType;
            fn inode_attr(&self) -> InodeAttr;
            fn file_attr(&self) -> FileAttr;
            fn mode(&self) -> InodeMode;
            fn size(&self) -> usize;
            fn atime(&self) -> Duration;
            fn set_atime(&self, time: Duration);
            fn mtime(&self) -> Duration;
            fn set_mtime(&self, time: Duration);
        }
    }
}

fn with_reader(
    file: &File,
    read: impl Fn(usize, &mut [u8], bool) -> Result<usize, Error> + Send + Sync + 'static,
) -> File {
    let inode = Arc::new(ReadInode {
        inner: file.dcache.inode().clone(),
        read,
    });
    File::new(
        Dcache::new_root(inode),
        file.access_mode(),
        file.open_flags(),
    )
    .unwrap()
}

#[test]
fn positional_reads_preserve_shared_offset() {
    let (_fs, file) = tmp_file(b"abcdefgh", AccessMode::O_RDWR);
    let file = Arc::new(file);
    let shared = file.clone();
    file.seek(SeekFrom::Start(5)).unwrap();

    let mut dst = [0; 3];
    assert_eq!(shared.read_at(1, &mut dst).unwrap(), 3);
    assert_eq!(&dst, b"bcd");
    shared.read_exact_at(2, &mut dst).unwrap();
    assert_eq!(&dst, b"cde");
    assert_eq!(file.offset(), 5);

    assert_eq!(file.read(&mut dst).unwrap(), 3);
    assert_eq!(&dst, b"fgh");
    assert_eq!(shared.offset(), 8);
}

#[test]
fn positional_reads_report_eof_without_moving_offset() {
    let (_fs, file) = tmp_file(b"abc", AccessMode::O_RDONLY);
    file.seek(SeekFrom::Start(1)).unwrap();
    let mut dst = [0; 4];
    assert_eq!(file.read_at(2, &mut dst).unwrap(), 1);
    assert_eq!(dst[0], b'c');
    assert_eq!(file.read_at(3, &mut dst).unwrap(), 0);
    assert_eq!(file.read_at(10, &mut dst).unwrap(), 0);
    assert_eq!(file.read_exact_at(0, &mut dst), Err(code::ENODATA));
    assert_eq!(&dst[..3], b"abc");
    assert_eq!(file.read_exact_at(3, &mut dst), Err(code::ENODATA));
    assert_eq!(file.offset(), 1);
}

#[test]
fn positional_reads_reject_write_only_files() {
    let (_fs, file) = tmp_file(b"abc", AccessMode::O_WRONLY);
    let file = with_reader(&file, |_, _, _| panic!("write-only read reached inode"));
    let mut dst = [0; 1];
    assert_eq!(file.read_at(0, &mut dst), Err(code::EACCES));
    assert_eq!(file.read_exact_at(0, &mut dst), Err(code::EACCES));
    assert_eq!(file.read_at(0, &mut []), Err(code::EACCES));
    assert_eq!(file.read_exact_at(0, &mut []), Err(code::EACCES));
    assert_eq!(file.offset(), 0);
}

#[test]
fn positional_reads_accept_empty_buffers() {
    let (_fs, file) = tmp_file(b"abc", AccessMode::O_RDONLY);
    file.seek(SeekFrom::Start(1)).unwrap();
    assert_eq!(file.read_at(3, &mut []).unwrap(), 0);
    assert_eq!(file.offset(), 1);
    let file = with_reader(&file, |_, _, _| panic!("empty exact read reached inode"));
    file.read_exact_at(u64::MAX, &mut []).unwrap();
    assert_eq!(file.offset(), 0);
}

#[test]
fn exact_positional_read_retries_short_reads() {
    let (_fs, file) = tmp_file(b"abcdefgh", AccessMode::O_RDONLY);
    let file = with_reader(&file, |offset, dst, nonblock| {
        assert!(!nonblock);
        let data = b"abcdefgh";
        let n = dst.len().min(2).min(data.len().saturating_sub(offset));
        dst[..n].copy_from_slice(&data[offset..offset + n]);
        Ok(n)
    });
    file.seek(SeekFrom::Start(7)).unwrap();
    let mut dst = [0; 5];
    file.read_exact_at(1, &mut dst).unwrap();
    assert_eq!(&dst, b"bcdef");
    assert_eq!(file.offset(), 7);
}

#[test]
fn positional_reads_forward_nonblock_and_errors() {
    let (_fs, file) = tmp_file(b"abc", AccessMode::O_RDONLY);
    let file = with_reader(&file, |offset, dst, nonblock| {
        if nonblock {
            if offset == 0 {
                dst[0] = b'a';
                return Ok(1);
            }
            Err(code::EAGAIN)
        } else {
            Err(code::EIO)
        }
    });
    file.seek(SeekFrom::Start(2)).unwrap();
    let mut dst = [0; 3];
    assert_eq!(file.read_at(0, &mut dst), Err(code::EIO));
    assert_eq!(file.read_exact_at(0, &mut dst), Err(code::EIO));
    file.set_open_flags(OpenFlags::O_NONBLOCK);
    assert_eq!(file.read_at(1, &mut dst), Err(code::EAGAIN));
    assert_eq!(file.read_exact_at(0, &mut dst), Err(code::EAGAIN));
    assert_eq!(dst[0], b'a');
    assert_eq!(file.offset(), 2);
}

#[test]
fn file_len_tracks_writes_and_truncation() {
    let (_fs, file) = tmp_file(b"", AccessMode::O_RDWR);
    assert_eq!(file.file_len().unwrap(), 0);
    assert_eq!(file.write(b"abcdef").unwrap(), 6);
    assert_eq!(file.file_len().unwrap(), 6);
    file.resize(2).unwrap();
    assert_eq!(file.file_len().unwrap(), 2);
    assert_eq!(file.offset(), 6);
}

#[cfg(target_pointer_width = "32")]
#[test]
fn positional_reads_reject_unrepresentable_offsets() {
    let (_fs, file) = tmp_file(b"", AccessMode::O_RDONLY);
    let file = with_reader(&file, |_, _, _| panic!("overflowing offset reached inode"));
    file.seek(SeekFrom::Start(1)).unwrap();
    let offset = u64::from(u32::MAX) + 1;
    assert_eq!(file.read_at(offset, &mut [0]), Err(code::EOVERFLOW));
    assert_eq!(file.read_exact_at(offset, &mut [0]), Err(code::EOVERFLOW));
    assert_eq!(file.offset(), 1);
}

#[cfg(target_pointer_width = "64")]
#[test]
fn exact_positional_read_rejects_offset_addition_overflow() {
    let (_fs, file) = tmp_file(b"", AccessMode::O_RDONLY);
    let file = with_reader(&file, |offset, dst, _| {
        assert_eq!(offset, usize::MAX);
        dst[0] = b'x';
        Ok(1)
    });
    file.seek(SeekFrom::Start(1)).unwrap();
    let mut dst = [0; 2];
    assert_eq!(file.read_exact_at(u64::MAX, &mut dst), Err(code::EOVERFLOW));
    assert_eq!(dst[0], b'x');
    assert_eq!(file.offset(), 1);
}

#[cfg(paging)]
mod mappings {
    use super::*;
    use crate::mm::{
        address_space::{vma::MemoryBackend, AddressSpace, Placement, MMAP_MIN_DEFAULT as PAGE},
        page_fault::{FaultAccess, PageFaultInfo, PageFaultKind, UserFaultError},
        MemFlags, VirtualAddress,
    };
    use blueos_test_macro::test;

    fn fault(space: &AddressSpace, addr: usize) -> Result<(), UserFaultError> {
        space.resolve_page_fault(&PageFaultInfo {
            access: FaultAccess::Read,
            kind: Some(PageFaultKind::Translation),
            fault_address: Some(VirtualAddress::new(addr)),
            level: None,
        })
    }

    #[test]
    fn replaced_vma_discards_inflight_file_page() {
        let (_fs, file) = tmp_file(b"source", AccessMode::O_RDONLY);
        let space = Arc::new(AddressSpace::new().unwrap());
        let weak = Arc::downgrade(&space);
        let flags = MemFlags::USER | MemFlags::READ;
        let file = with_reader(&file, move |_, dst, _| {
            weak.upgrade()
                .unwrap()
                .map_private(
                    Placement::Fixed {
                        start: PAGE,
                        replace: true,
                    },
                    PAGE,
                    flags,
                    MemoryBackend::Anonymous,
                )
                .unwrap();
            dst.fill(0xa5);
            Ok(dst.len())
        });
        space
            .map_private(
                Placement::Fixed {
                    start: PAGE,
                    replace: false,
                },
                PAGE,
                flags,
                MemoryBackend::File {
                    source: file.mapping_source().unwrap(),
                    offset: 0,
                },
            )
            .unwrap();
        fault(&space, PAGE).unwrap();
        let mut byte = [0xff];
        space.read_image(PAGE, &mut byte).unwrap();
        assert_eq!(byte, [0]);
    }

    #[cfg(all(user_mode, target_arch = "aarch64"))]
    core::arch::global_asm!(
        ".pushsection .rodata",
        ".balign 4",
        "blueos_file_page_start:",
        "mov w0, #42",
        "str w0, [sp]",
        "stur wzr, [sp, #-4]",
        "1: b 1b",
        "blueos_file_page_end:",
        ".popsection",
    );

    #[cfg(all(user_mode, target_arch = "aarch64"))]
    #[test]
    fn el0_executes_private_file_page_on_first_fetch() {
        use crate::{
            process::{ProcessManager, ProcessState},
            scheduler, thread,
            time::Tick,
        };
        unsafe extern "C" {
            static blueos_file_page_start: u8;
            static blueos_file_page_end: u8;
        }
        let start = &raw const blueos_file_page_start;
        let len = (&raw const blueos_file_page_end).addr() - start.addr();
        // Both labels bound the immutable instruction sequence above.
        let code = unsafe { core::slice::from_raw_parts(start, len) };
        let (_fs, file) = tmp_file(code, AccessMode::O_RDONLY);
        let manager = ProcessManager::get();
        let process = manager
            .create_process(Arc::downgrade(manager.root_process()))
            .unwrap();
        let space = process.address_space();
        let stack = space.init_user_stack(PAGE).unwrap();
        space
            .map_private(
                Placement::Fixed {
                    start: PAGE,
                    replace: false,
                },
                PAGE,
                MemFlags::READ | MemFlags::EXECUTE | MemFlags::USER,
                MemoryBackend::File {
                    source: file.mapping_source().unwrap(),
                    offset: 0,
                },
            )
            .unwrap();
        drop(file);
        let task = thread::Builder::user(PAGE, stack.bottom())
            .set_stack(thread::Stack::from_size(16384).unwrap())
            .build();
        assert!(process.add_thread(task.clone()));
        scheduler::queue_ready_thread(thread::IDLE, task).unwrap();
        // The user store just below the stack retires the process on its guard.
        let deadline = Tick::after(Tick::from_millis(5000));
        while process.state() != ProcessState::Dead {
            assert!(!deadline.is_elapsed());
            scheduler::yield_me();
        }
        let mut value = [0; 4];
        space.read_image(stack.bottom(), &mut value).unwrap();
        assert_eq!(u32::from_le_bytes(value), 42);
    }

    #[cfg(all(enable_process, enable_syscall, syscall_mode = "linux_abi"))]
    #[test]
    fn private_mmap_after_close_split_and_fork() {
        use crate::{
            process::ProcessManager,
            scheduler,
            sync::ConstBarrier,
            syscall_handlers::{dispatch_syscall, Context},
            thread::{Builder, Entry, IDLE},
        };
        use linux_syscalls::LinuxSysno;
        let manager = ProcessManager::get();
        let process = manager
            .create_process(Arc::downgrade(manager.root_process()))
            .unwrap();
        let done = Arc::new(ConstBarrier::<2>::new());
        let worker_done = done.clone();
        let worker = Builder::new(Entry::Closure(alloc::boxed::Box::new(move || {
            let mut data = alloc::vec![0u8; 3 * PAGE + 2];
            data[PAGE] = 0x39;
            data[3 * PAGE..].copy_from_slice(b"ok");
            let (_fs, file) = tmp_file(&data, AccessMode::O_RDONLY);
            let process = crate::process::current_process().unwrap();
            let space = process.address_space();
            let inode = file.dcache().inode().clone();
            let fd = process.fd_manager().irqsave_lock().alloc_fd(Arc::new(file));
            let addr = dispatch_syscall(&Context {
                nr: LinuxSysno::Mmap as usize,
                args: [0, 4 * PAGE, 3, 2, fd as usize, PAGE],
            });
            assert!((addr as isize) > 0);
            assert_eq!(crate::vfs::syscalls::close(fd), 0);
            assert!(space.read_image(addr, &mut [0]).is_err());
            assert_eq!(
                dispatch_syscall(&Context {
                    nr: LinuxSysno::Munmap as usize,
                    args: [addr + PAGE, PAGE, 0, 0, 0, 0]
                }),
                0
            );
            assert_eq!(fault(space, addr + PAGE), Err(UserFaultError::Unmapped));
            fault(space, addr).unwrap();
            let mut byte = [0];
            space.read_image(addr, &mut byte).unwrap();
            assert_eq!(byte, [0x39]);
            space.write_image(addr, &[0x51]).unwrap();
            let child = AddressSpace::new().unwrap();
            child.duplicate_from(space).unwrap();
            child.write_image(addr, &[0x77]).unwrap();
            let mut parent_byte = [0];
            space.read_image(addr, &mut parent_byte).unwrap();
            assert_eq!(parent_byte, [0x51]);
            assert_eq!(inode.read_at(PAGE, &mut byte, false).unwrap(), 1);
            assert_eq!(byte, [0x39]);
            let mut tail = [0xff; 3];
            for owner in [space, &child] {
                assert!(owner.read_image(addr + 2 * PAGE, &mut tail).is_err());
                fault(owner, addr + 2 * PAGE).unwrap();
                owner.read_image(addr + 2 * PAGE, &mut tail).unwrap();
                assert_eq!(&tail, b"ok\0");
                assert_eq!(
                    fault(owner, addr + 3 * PAGE),
                    Err(UserFaultError::BeyondEof)
                );
            }
            worker_done.wait();
        })))
        .set_stack(crate::thread::Stack::from_size(16384).unwrap())
        .build();
        assert!(process.add_thread(worker.clone()));
        scheduler::queue_ready_thread(IDLE, worker).unwrap();
        done.wait();
    }
}
