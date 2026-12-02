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

#![no_std]
#![no_main]

extern crate librs;
extern crate rsrt;

use blueos::{scheduler::InsertToEnd, sync::Semaphore, thread, time::Tick};
use core::{
    ffi::CStr,
    sync::atomic::{AtomicBool, Ordering},
};

fn measure(label: &CStr, mut round_trip: impl FnMut()) {
    for _ in 0..6 {
        let end = Tick::after(Tick::from_millis(2000));
        let mut completed = 0u32;
        while !end.is_elapsed() {
            round_trip();
            completed += 1;
        }
        unsafe { libc::printf(c"%s per 2 s: %u\n".as_ptr(), label.as_ptr(), completed) };
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    librs::stdio::init();
    librs::pthread::register_my_posix_tcb();

    blueos::static_arc! {
        REQUEST(Semaphore, Semaphore::new()),
    }
    blueos::static_arc! {
        REPLY(Semaphore, Semaphore::new()),
    }
    static STOP: AtomicBool = AtomicBool::new(false);

    assert!(REQUEST.init(1));
    measure(c"Uncontended acquire/release", || {
        assert!(REQUEST.acquire_notimeout::<InsertToEnd>());
        REQUEST.release();
    });

    // Start both directions empty, with one outstanding request per round trip.
    assert!(REQUEST.acquire_notimeout::<InsertToEnd>());
    assert!(REPLY.init(0));
    thread::spawn(|| loop {
        assert!(REQUEST.acquire_notimeout::<InsertToEnd>());
        if STOP.load(Ordering::Acquire) {
            break;
        }
        REPLY.release();
    })
    .unwrap();
    measure(c"Two-thread round trips", || {
        REQUEST.release();
        assert!(REPLY.acquire_notimeout::<InsertToEnd>());
    });
    STOP.store(true, Ordering::Release);
    REQUEST.release();
    0
}
