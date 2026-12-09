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

//! Kernel host adapters for loading ELF images.
//!
//! The loader core stays independent of kernel types. This module supplies
//! memory mapping, instruction publication and the native profile. Flat
//! applications keep their image and ABI buffers in startup storage. User-mode
//! callers supply an address space and receive the mapped executable and its
//! optional interpreter.

pub mod adapters;
pub(crate) mod application;
mod load;
pub(crate) mod startup;

pub use adapters::flat_memory::init_fixed_regions;
pub use application::{Application, ApplicationError, ApplicationExit, ApplicationState};
pub use blueos_header::startup::StartupArguments;
#[cfg(user_mode)]
pub(crate) use load::load_user_elf;
pub use load::{board_load_profile, load_image, load_request};
pub use startup::{ElfAuxv, StartupError, StartupStorage};
