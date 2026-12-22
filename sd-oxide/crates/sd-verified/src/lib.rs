// SPDX-License-Identifier: LGPL-2.1-or-later
//! Verified primitives shared by the sd-oxide crates: the loops over bytes
//! and numbers that the ports of systemd's code are built from, each
//! proved once with [Verus]. Nothing here knows about unit files; what
//! does lives in `sd-unit-file`.
//!
//! Every module header says exactly what is proved and what is not, and
//! `docs/properties/` lists the properties that stand apart from the code.
//! A plain `cargo build` erases specifications and proofs.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![forbid(unsafe_code)]

pub mod ascii;
pub mod bus_names;
pub mod bus_signature;
pub mod bus_wire;
pub mod byte_order;
pub mod bytes;
pub mod civil;
pub mod fnmatch;
pub mod hex;
pub mod hmac;
pub mod id128;
pub mod json;
pub mod num;
pub mod sha256;
pub mod tz;
pub mod utf8;
pub mod vercmp;
