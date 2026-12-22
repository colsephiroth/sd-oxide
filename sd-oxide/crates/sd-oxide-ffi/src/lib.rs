// SPDX-License-Identifier: LGPL-2.1-or-later
//! C entry points for the finished ports: `extern "C"` functions with the
//! names, prototypes and behaviour of systemd v263's own, which systemd's
//! build links in place of the C definitions when configured with
//! `-Dsd-oxide=true` (see
//! `docs/swapping.md`).
//!
//! - [`cmem`] is the boundary: the only module with `unsafe`, with the
//!   helpers every shim is built from, proved with Verus on top of a few
//!   trusted primitives. Its header states the one assumption about what C
//!   passes in.
//! - [`unit_name`] has the functions of `src/basic/unit-name.c`,
//!   [`extract_word`] `extract_first_word()` of `src/basic/extract-word.c`,
//!   [`parse_util`] the number and mode parsing of `src/basic/parse-util.c`,
//!   [`time_util`] the time-span and time-zone parsing of
//!   `src/basic/time-util.c`, [`percent_util`] the permyriad parsing of
//!   `src/basic/percent-util.c`.
//!   Each is a `shim!`: argument conversion by `cmem`, a body in safe Rust
//!   that calls the verified port in `sd-unit-file`, and a `cmem` function
//!   for the way out.
//!
//! `tools/progress.py` reads the names of the `shim!` functions: those are
//! the functions with status `swapped` in `port-map.tsv`.
#![deny(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]

pub mod cgroup_util;
pub mod cmem;
pub mod extract_word;
pub mod parse_util;
pub mod path_util;
pub mod percent_util;
pub mod time_util;
pub mod unit_name;
