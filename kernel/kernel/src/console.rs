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
    devices::console::get_console,
    sync::SpinLock,
};
use blueos_infra::no_let_underscore::IgnoreResult;
use core::{fmt, str};

/// Serialises whole-line console writes across SMP cores. Without this, two
/// `kprintln!` from different hart's trap paths interleave mid-line and the
/// resulting mangled stream breaks host-side log regexes — see PR #16 where
/// fork's two child/parent "user thread exiting" lines collapsed into one,
/// the status codes got rearranged, and the QEMU checker never fired
/// SUCCEED-ON-COUNTS.
///
/// `EarlyConsole` (boot-before-console) stays unsynchronised; it runs before
/// other cores exist.
static CONSOLE_WRITE_LOCK: SpinLock<()> = SpinLock::new(());

#[macro_export]
macro_rules! kprintln {
    ($fmt:expr_2021) => ({
        use core::fmt::Write;
        let mut writer = $crate::console::Console {};
        writer.write_fmt(format_args!(concat!($fmt, "\n"))).unwrap();
    });
    ($fmt:expr_2021, $($arg:tt)*) => ({
        use core::fmt::Write;
        let mut writer = $crate::console::Console {};
        writer.write_fmt(format_args!(concat!($fmt, "\n"), $($arg)*)).unwrap();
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
        // Acquire the whole-line lock before the first byte so two callers
        // from different harts cannot interleave mid-format-string.
        let _guard = CONSOLE_WRITE_LOCK.irqsave_lock();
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
