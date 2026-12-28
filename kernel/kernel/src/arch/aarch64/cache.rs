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

//! D-/I-cache maintenance for freshly written executable frames. The pager
//! passes the kernel direct-map address before publishing the user PTE.

use core::arch::asm;

use aarch64_cpu::asm::barrier::{dsb, isb, ISH, SY};

use blueos_loader::{
    error::{ErrorContext, LoadErrorKind},
    memory::{TargetAddress, TargetRange},
    CodeCache, LoadError, LoadResult,
};

/// Make writes through the kernel direct map visible to instruction fetch
/// before the pager installs the executable user mapping.
pub(crate) fn sync_executable_frame(bytes: &[u8]) -> LoadResult<()> {
    let start = TargetAddress::new(bytes.as_ptr() as u64);
    Aarch64CodeCache::new().synchronize(TargetRange::new(start, bytes.len() as u64))
}

/// Synchronize a range mapped on the calling CPU.
pub struct Aarch64CodeCache;

impl Aarch64CodeCache {
    pub fn new() -> Self {
        Self
    }

    /// Size in bytes of one D-cache line, derived from `CTR_EL0.DminLine` as
    /// `4 << DminLine`. Reads `CTR_EL0` directly via `mrs`; the `aarch64-cpu`
    /// crate exposes no register struct for it and EL1 reads are untrapped by
    /// the kernel's `SCTLR_EL1` configuration.
    #[inline]
    fn d_cache_line_size() -> usize {
        let ctr: usize;
        // SAFETY: `mrs` of CTR_EL0 is a register read with no side effects at
        // EL1; the value is constant for the implementation. Condition flags
        // are unchanged.
        unsafe {
            asm!(
                "mrs {ctr}, ctr_el0",
                ctr = out(reg) ctr,
                options(nostack, preserves_flags),
            );
        }
        4usize << (ctr & 0xf)
    }
}

impl CodeCache for Aarch64CodeCache {
    fn synchronize(&mut self, executable: TargetRange) -> LoadResult<()> {
        // A DminLine is always a power of two (CTR_EL0 guarantee), so masking
        // is a valid alignment. Compute it once; an empty range still needs the
        // I-cache invalidate + barriers to order any prior writes.
        let d_line = Self::d_cache_line_size();

        if !executable.is_empty() {
            let start = executable.start().get();
            // `end` checks `start + len` overflow and returns the exclusive end.
            let end = executable.end()?.get();

            // Align the first VA down to its cache line; `DC CVAU` cleans the
            // whole line containing the supplied VA, so one call per line is
            // sufficient. Stepping by `d_line` then visits every line in
            // the entire supplied range.
            let mut line_start = start & !(d_line as u64 - 1);
            while line_start < end {
                // SAFETY: the caller retains a mapped alias throughout the clean.
                unsafe { clean_d_cache_line(line_start as usize) };
                line_start = line_start.checked_add(d_line as u64).ok_or_else(|| {
                    LoadError::new(LoadErrorKind::IntegerOverflow, ErrorContext::None)
                })?;
            }
        }

        // Publish the D-cache clean before I-cache invalidation.
        dsb(ISH);
        // Full inner-shareable I-cache invalidate: no VA/translation dependency,
        // correct under SMP. Simpler and SMP-safe versus per-line `IC IVAU`, and
        // matches the canonical post-write icache sequence.
        // SAFETY: `IC IALLUIS` is a global icache invalidate with no soundness
        // precondition beyond running at EL1; it does not touch memory.
        unsafe { invalidate_i_cache_all() };
        dsb(ISH);
        // `isb` only accepts `SY` (the `aarch64-cpu` crate implements `Isb` for
        // `SY` alone), which matches the canonical post-ic-invalidate sequence.
        isb(SY);
        Ok(())
    }
}

/// `dc cvau, <va>` — clean data cache by VA to the point of unification.
///
/// `DC CVAU` operates on the cache line containing the supplied VA; passing
/// any address within the line is sufficient. The VA must be mapped in the
/// current translation regime.
#[inline]
unsafe fn clean_d_cache_line(va: usize) {
    unsafe {
        asm!(
            "dc cvau, {va}",
            va = in(reg) va,
            options(nostack, preserves_flags),
        );
    }
}

/// `ic ialluis` — invalidate the entire I-cache, inner-shareable. Callers
/// issue `dsb ish` + `isb` to complete the sequence.
#[inline]
unsafe fn invalidate_i_cache_all() {
    unsafe {
        asm!("ic ialluis", options(nostack, preserves_flags));
    }
}
