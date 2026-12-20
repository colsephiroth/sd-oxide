#!/bin/sh
# SPDX-License-Identifier: LGPL-2.1-or-later
# Checks the proofs in the `verus!` blocks of sd-unit-file.
#
# Needs the Verus release that matches the `vstd` version pinned in
# crates/sd-unit-file/Cargo.toml (0.2026.12.13.c2ee748), with the Rust
# toolchain it asks for installed through rustup. `verus` is taken from
# $VERUS, or from $PATH. Further arguments go to verus, e.g. `--time`.
set -eu
cd "$(dirname "$0")/.."
exec "${VERUS:-verus}" --crate-type=lib crates/sd-unit-file/src/lib.rs "$@"
