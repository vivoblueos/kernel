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

use crate::{arch, kprintln, scheduler, sync::SpinLock, thread::Thread, time};
use log::{LevelFilter, Metadata, Record};

static LOGGER_MUTEX: SpinLock<()> = SpinLock::new(());

struct Logger;

#[cfg(log_level_off)]
const DEFAULT_LOG_LEVEL: LevelFilter = LevelFilter::Off;
#[cfg(log_level_error)]
const DEFAULT_LOG_LEVEL: LevelFilter = LevelFilter::Error;
#[cfg(log_level_warn)]
const DEFAULT_LOG_LEVEL: LevelFilter = LevelFilter::Warn;
#[cfg(log_level_info)]
const DEFAULT_LOG_LEVEL: LevelFilter = LevelFilter::Info;
#[cfg(log_level_debug)]
const DEFAULT_LOG_LEVEL: LevelFilter = LevelFilter::Debug;
#[cfg(log_level_trace)]
const DEFAULT_LOG_LEVEL: LevelFilter = LevelFilter::Trace;

/// log init
pub fn logger_init() {
    static LOGGER: Logger = Logger {};
    log::set_max_level(DEFAULT_LOG_LEVEL);
    log::set_logger(&LOGGER).unwrap();
}

///impl log for Logger
impl log::Log for Logger {
    fn enabled(&self, metadata: &Metadata) -> bool {
        metadata.level() <= log::max_level()
    }

    fn log(&self, record: &Record) {
        if !self.enabled(record.metadata()) {
            return;
        }
        // Hold this lock across the whole `kprintln!` call so the
        // timestamp/cpu/tid prefix and the record body land on the same line;
        // otherwise two trap paths on different harts interleave mid-line (see
        // PR #16 fork_smoke where both parent and child ExitThread logs
        // collapsed into one). The console layer takes the matching
        // whole-record lock below us, so a direct `kprintln!` caller is
        // serialised against a logger record as well.
        //
        // `try_` on purpose: this is a non-reentrant spinlock held for the
        // duration of a formatting pass, and the panic path logs from inside
        // arbitrary kernel state. Blocking there would turn "one core died"
        // into "every core that tries to complain dies", so a contended
        // acquire degrades to interleaved output instead.
        let _guard = LOGGER_MUTEX.try_irqsave_lock();
        let timestamp = time::now().as_millis();
        let tid = scheduler::current_thread_id();
        let cpu = arch::current_cpu_id();
        #[cfg(not(test))]
        kprintln!(
            "[T:{:09} C:{} TH:0x{:x}][{}] {} ",
            timestamp,
            cpu,
            tid,
            record.level(),
            record.args()
        );
        #[cfg(test)]
        semihosting::println!(
            "[T:{:09} C:{} TH:0x{:x}][{}] {} ",
            timestamp,
            cpu,
            tid,
            record.level(),
            record.args()
        );
    }

    fn flush(&self) {}
}
