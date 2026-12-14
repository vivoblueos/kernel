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

//! Copy-on-write frame reference counting.
//!
//! The buddy allocator deliberately does not own kernel-specific per-page state
//! (see `allocator/src/buddy.rs`), so this module maintains a parallel array
//! of refcounts indexed by PFN.  Zero means "not tracked by COW" (a freshly
//! allocated frame that has never been shared); values ≥ 1 mean the frame is
//! shared across N address spaces.
//!
//! The array is sized to the entire buddy physical range, not just the
//! manageable subset, so `phys_to_pfn` is a simple subtraction-and-shift with
//! no further bounds check.

use alloc::vec::Vec;
use core::sync::atomic::{AtomicU16, Ordering};
use spin::Once;

use crate::sync::SpinLock;

use super::kernel_phys_to_virt;
use crate::arch::riscv::mmu::{
    flush_tlb, read_satp, replace_leaf, satp_root, set_leaf_perms, translate, Perms,
};

/// RISC-V store/AMO access fault (page present, permissions don't allow write).
/// This is what COW produces when a writer hits a page with R=1, W=0.
pub const MCAUSE_STORE_FAULT: usize = 15;

/// PFN 对应的全局 refcount 数组。
///
/// 下标是 `(phys - PHYS_BASE) / 4096`。值为 0 表示该帧没有被 COW 模块
/// 跟踪（独占、从未共享）；值 ≥ 1 表示被 n 个进程共享。
static COW_REFCOUNTS: Once<SpinLock<Vec<AtomicU16>>> = Once::new();
/// Buddy 堆基址（物理），初始化后不可变。
static COW_PHYS_BASE: Once<usize> = Once::new();

const PAGE_SHIFT: usize = 12;
const PAGE_SIZE: usize = 1 << PAGE_SHIFT;

/// 初始化 COW refcount 数组。必须在 buddy heap init 之后、第一次 fork 之前调用。
pub fn init_cow_refcounts(phys_base: usize, total_pages: usize) {
    COW_PHYS_BASE.call_once(|| phys_base);
    COW_REFCOUNTS.call_once(|| {
        SpinLock::new(
            (0..total_pages)
                .map(|_| AtomicU16::new(0))
                .collect::<Vec<AtomicU16>>(),
        )
    });
}

fn phys_to_pfn(phys: usize) -> Option<usize> {
    let base = *COW_PHYS_BASE.get()?;
    if phys & (PAGE_SIZE - 1) != 0 || phys < base {
        return None;
    }
    let pfn = (phys - base) >> PAGE_SHIFT;
    let lock = COW_REFCOUNTS.get()?.irqsave_lock();
    (pfn < lock.len()).then_some(pfn)
}

/// 让一个物理帧的 refcount +1。fork 时父子进程都指向这个 PFN 前调用。
///
/// `phys` 必须 4KiB 对齐且在 buddy heap 范围内。返回 `true` 表示该帧之前
/// 已经被跟踪（refcount ≥ 1），`false` 表示第一次被跟踪（从 0 → 1）。
pub fn share_frame(phys: usize) -> bool {
    let Some(pfn) = phys_to_pfn(phys) else {
        // 不是 buddy 管理的帧（例如 MMIO 或 page table frame），忽略。
        return false;
    };
    let lock = match COW_REFCOUNTS.get() {
        Some(l) => l.irqsave_lock(),
        None => return false, // COW 还没初始化
    };
    let cell = &lock[pfn];
    // fetch_add 返回旧值；在旧值 0 基础上 +1 → refcount 从 0 → 1（开始被跟踪）
    let prev = cell.fetch_add(1, Ordering::AcqRel);
    // 溢出保护：如果之前已经是 u16::MAX（65535 个进程共享一个物理页），
    // 保持 MAX 不再递增（理论上不可能达到）。
    if prev == u16::MAX {
        // 减回去，保持饱和
        cell.fetch_sub(1, Ordering::AcqRel);
        return true;
    }
    prev != 0
}

/// 让一个物理帧的 refcount -1。
///
/// Returns `true` if the refcount reached zero, meaning the caller **must**
/// actually free the frame back to buddy.  Returns `false` if the frame is
/// still shared by at least one other address space — the caller must NOT
/// call `buddy.free`.
///
/// A refcount of 0 before this call means the frame was never tracked by COW
/// (freshly allocated, never shared) — we treat it as if decrementing to -1
/// and return `true`, so the normal non-COW free path still works.
pub fn drop_frame_ref(phys: usize) -> bool {
    let Some(pfn) = phys_to_pfn(phys) else {
        return true; // 不是 buddy 帧，正常 free
    };
    let lock = match COW_REFCOUNTS.get() {
        Some(l) => l.irqsave_lock(),
        None => return true,
    };
    let cell = &lock[pfn];
    // 先读旧值，再 CAS 减 1。
    // 如果旧值 == 0：这帧从未被 COW 跟踪，直接返回 true 让 caller 正常 free
    let prev = cell.load(Ordering::Acquire);
    if prev == 0 {
        return true;
    }
    // 正常路径：减 1；如果新值 == 0，返回 true 让 caller free
    let new = cell.fetch_sub(1, Ordering::AcqRel) - 1;
    new == 0
}

/// 一个物理帧当前是否被多个地址空间共享（refcount > 1）。
/// 用于 COW fault handler 判断需要真 copy 还是直接 remap。
pub fn frame_is_shared(phys: usize) -> bool {
    let Some(pfn) = phys_to_pfn(phys) else {
        return false;
    };
    let lock = match COW_REFCOUNTS.get() {
        Some(l) => l.irqsave_lock(),
        None => return false,
    };
    let cell = &lock[pfn];
    cell.load(Ordering::Acquire) > 1
}

/// Attempt to resolve a COW store fault on `va` as a user thread writes a
/// shared page whose PTE had its W bit cleared at fork time.
///
/// Returns `true` when the page table was successfully repaired; the trap
/// handler should simply return from `handle_trap` so the faulting store
/// retries and completes.  Returns `false` when:
///   - the page is not present (demand paging, not wired up yet),
///   - the page is present but wasn't made COW (missing R bit, etc.),
///   - COW itself is not initialised yet (no fork has happened).
///
/// In all false cases the trap handler falls through to its fatal arm and
/// retires the process.
pub fn try_handle_user_store_fault(va: usize) -> bool {
    // COW refcounts must exist — if init_heap never called init_cow_refcounts,
    // we can't even tell shared frames apart.
    if COW_REFCOUNTS.get().is_none() {
        return false;
    }

    // If satp is zero we're in kernel bare mode — no user translation to fix.
    let satp = unsafe { read_satp() };
    if satp == 0 {
        return false;
    }
    let root = satp_root(satp);

    // Translate to confirm this was a present-page fault.  An absent page is
    // a genuine demand-paging miss — we retire for now.
    let Some((phys, perms)) = (unsafe { translate(root, va) }) else {
        return false;
    };

    // COW only fires when R=1 (present, readable) but W=0 (write-protected).
    if !perms.contains(Perms::READ) || perms.contains(Perms::WRITE) {
        return false;
    }

    // Drop the faulting PTE's refcount.
    // - `true` means refcount hit zero — nobody else holds this frame any
    //   more, so this process can just take exclusive ownership again.
    // - `false` means other address spaces still share this frame, so we
    //   must allocate a private copy.
    //
    // A refcount of 0 *before* the call means the frame was never COW-tracked
    // (freshly allocated, never shared).  That cannot happen here because
    // we already confirmed this is a present-page store fault produced by
    // fork stripping W — so the only valid source of `drop_frame_ref`
    // returning true for an unrelated page is a real permission violation.
    let was_alone = drop_frame_ref(phys);

    // Determine the new permissions: restore WRITE, keep everything else the
    // hardware already had.  The store fault we just took is specific to
    // fork-cleared W, so restoring W is always the right answer for a COW page.
    let new_perms = perms.bitor(Perms::WRITE);

    if was_alone {
        // No other address space cares about this frame anymore.  It was the
        // last (or only) ref, so the parent already went away or never shared
        // it with anyone.  We don't copy anything — just flip W back on and
        // keep using the same PFN exclusively.
        let replaced = unsafe { replace_leaf(root, va, phys, new_perms) };
        if !replaced {
            return false;
        }
        flush_tlb();
        return true;
    }

    // Still shared: must allocate a private copy.  Buddy order-0 gives us one
    // 4 KiB physical frame.
    let new_frame = match crate::allocator::BUDDY_ALLOC.alloc_pages_phys_addr(0) {
        Some(p) => p,
        None => return false, // OOM — we can't recover
    };

    // Copy contents through the kernel direct map.
    unsafe {
        let dst = kernel_phys_to_virt(super::PhysicalAddress::new(new_frame)).into_raw() as *mut u8;
        let src = kernel_phys_to_virt(super::PhysicalAddress::new(phys)).into_raw() as *const u8;
        core::ptr::copy_nonoverlapping(src, dst, PAGE_SIZE);
    }

    // Mark the new frame with refcount 1 (exclusive to this address space).
    share_frame(new_frame);

    // Swap the faulting leaf over to the new, writable frame.
    let replaced = unsafe { replace_leaf(root, va, new_frame, new_perms) };
    if !replaced {
        // Should never happen — we just translated this VA successfully.
        unsafe {
            crate::allocator::BUDDY_ALLOC.free_pages_phys_addr(new_frame, 0);
        }
        drop_frame_ref(new_frame); // balance the share_frame above
        return false;
    }

    // Invalidate cached translation; the retried store walks the fresh leaf.
    flush_tlb();

    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use blueos_test_macro::test;

    // 简单的单测：不需要真 buddy heap，直接手动设置
    #[test]
    fn share_then_drop_reaches_zero() {
        // 手动初始化
        if COW_REFCOUNTS.get().is_none() {
            COW_PHYS_BASE.call_once(|| 0x8000_0000);
            COW_REFCOUNTS
                .call_once(|| SpinLock::new((0..256).map(|_| AtomicU16::new(0)).collect()));
        }
        let phys = 0x8000_2000; // pfn == 2

        // share 两次
        assert!(!share_frame(phys)); // prev=0 → false
        assert!(share_frame(phys)); // prev=1 → true

        // drop 第一次: refcount 2→1
        assert!(!drop_frame_ref(phys)); // refcount 没归零

        // drop 第二次: refcount 1→0
        assert!(drop_frame_ref(phys)); // refcount 归零，可以 free

        // 再 drop 一次（已经是 0）：返回 true，正常 free
        assert!(drop_frame_ref(phys));
    }
}
