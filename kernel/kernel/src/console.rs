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

use crate::{devices::console::get_console, sync::SpinLock};
use blueos_infra::no_let_underscore::IgnoreResult;
use core::{fmt, str};

/// Serialises whole-record console writes across SMP cores. Without this, two
/// `kprintln!` from different hart's trap paths interleave mid-line and the
/// resulting mangled stream breaks host-side log regexes — see PR #16 where
/// fork's two child/parent "user thread exiting" lines collapsed into one,
/// the status codes got rearranged, and the QEMU checker never fired
/// SUCCEED-ON-COUNTS.
///
/// The lock must cover **one whole `format_args!` record**, not one
/// `write_str` chunk: `write_fmt` calls `write_str` once per literal piece and
/// once per argument, so a per-chunk lock still lets another hart slip in
/// between two pieces of the same line. That is why the guard lives here, in
/// the single entry point the `kprintln!` macro uses, and not in
/// `Console::write_str`.
///
/// `EarlyConsole` (boot-before-console) stays unsynchronised; it runs before
/// other cores exist.
static CONSOLE_WRITE_LOCK: SpinLock<()> = SpinLock::new(());

/// Print one whole formatted record while holding the console write lock.
///
/// Acquired with `try_irqsave_lock` rather than a blocking acquire: a core
/// that panics while another core is mid-record must still be able to print,
/// because that record may never finish. Interleaved output in that narrow
/// window is strictly better than a lockup on the panic path.
pub fn write_record(args: core::fmt::Arguments<'_>) {
    let _guard = CONSOLE_WRITE_LOCK.try_irqsave_lock();
    emit(args);
}

fn emit(args: core::fmt::Arguments<'_>) {
    use core::fmt::Write;
    Console {}.write_fmt(args).ok();
}

#[macro_export]
macro_rules! kprintln {
    ($fmt:expr_2021) => ({
        $crate::console::write_record(format_args!(concat!($fmt, "\n")));
    });
    ($fmt:expr_2021, $($arg:tt)*) => ({
        $crate::console::write_record(format_args!(concat!($fmt, "\n"), $($arg)*));
    });
}

/// Provides a way to print messages before the console device is initialized.
/// It directly writes to the UART registers, so it can be used in the early
/// stage of the kernel initialization.
#[macro_export]
macro_rules! kearly_println {
    ($fmt:expr_2021) => ({
        use core::fmt::Write;
        let mut writer = $crate::console::EarlyConsole {};
        writer.write_fmt(format_args!(concat!($fmt, "\n"))).unwrap();
    });
    ($fmt:expr_2021, $($arg:tt)*) => ({
        use core::fmt::Write;
        let mut writer = $crate::console::EarlyConsole {};
        writer.write_fmt(format_args!(concat!($fmt, "\n"), $($arg)*)).unwrap();
    });
}

pub struct Console;
impl fmt::Write for Console {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        // Deliberately unlocked: the whole-record lock is taken once by
        // `write_record` (i.e. by `kprintln!`). Locking here as well would
        // self-deadlock on the non-reentrant spinlock, and locking here
        // instead would only serialise individual `write_str` chunks — two
        // harts could still interleave between two chunks of one line.
        get_console().write(0, s.as_bytes(), true).ignore_result();
        Ok(())
    }
}

pub struct EarlyConsole;
impl fmt::Write for EarlyConsole {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        use blueos_hal::{Has8bitDataReg, HasFifo, HasLineStatusReg};
        let uart = crate::boards::get_device!(console_uart);
        for byte in s.as_bytes() {
            #[cfg(usb_serial)]
            if uart.is_bus_busy() {
                continue;
            }

            while uart.is_bus_busy() {}
            uart.write_data8(*byte);
            uart.flush_tx_fifo();
        }
        Ok(())
    }
}
