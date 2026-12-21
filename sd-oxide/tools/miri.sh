#!/bin/sh
# SPDX-License-Identifier: LGPL-2.1-or-later
# Runs the tests of the two C interfaces under Miri, with its leak checker:
# those of crates/sd-oxide-ffi, so the unsafe code in cmem.rs is executed,
# not only read, and tests/cabi.rs of crates/libsystemd for cabi.rs.
#
# Not run: the unsafe code in crates/libsystemd/src/sys.rs. Those are calls
# of C library functions (fcntl, statx, sendmsg, ...), which Miri does not
# execute; the exported functions that make them are covered by the
# differential tests instead, which are compiled out under Miri.
#
# Miri needs a nightly toolchain. MIRI_TOOLCHAIN names the bin/ directory of
# one that has the miri and rust-src components, installed for instance with
#
#   RUSTUP_HOME=~/.local/share/miri/rustup CARGO_HOME=~/.local/share/miri/cargo \
#       rustup toolchain install nightly --profile minimal --component miri --component rust-src
#
# which touches neither the system's cargo nor the toolchain Verus is pinned
# to. The default is that location.
set -eu
cd "$(dirname "$0")/.."
RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.local/share/miri/rustup}
CARGO_HOME=${CARGO_HOME:-$HOME/.local/share/miri/cargo}
export RUSTUP_HOME CARGO_HOME
bin=${MIRI_TOOLCHAIN:-$RUSTUP_HOME/toolchains/nightly-x86_64-unknown-linux-gnu/bin}
if ! [ -x "$bin/cargo-miri" ]; then
    echo "miri.sh: no cargo-miri in $bin (see the head of this script)" >&2
    exit 2
fi
PATH=$bin:$PATH CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-target/miri} exec cargo miri test -p sd-oxide-ffi -p libsystemd "$@"
