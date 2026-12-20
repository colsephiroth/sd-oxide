#!/bin/sh
# SPDX-License-Identifier: LGPL-2.1-or-later
# Checks the proofs in the `verus!` blocks of the sd-oxide crates.
#
# Needs the Verus release that matches the `vstd` version pinned in the
# crates' Cargo.toml (0.2026.12.13.c2ee748), with the Rust toolchain it asks
# for installed through rustup. `verus` is taken from $VERUS, or from $PATH.
# Further arguments go to every verus run, e.g. `--time`.
#
# The crates are checked one after the other, in the order of their
# dependencies. A crate that others build on is also compiled, and its
# specifications exported, into target/verus/ (`--export` writes the .vir
# file that `--import` of the next crate reads, `--compile` the .rlib that
# `--extern` names): that is how Verus verifies several crates without
# cargo. Verus prints one "verification results::" line per crate; the last
# line printed here adds them up.
set -eu
cd "$(dirname "$0")/.."
verus=${VERUS:-verus}
out=target/verus
mkdir -p "$out"
log=$(mktemp)
trap 'rm -f "$log"' EXIT

run() {
    # verus's exit status, with its output shown and kept for the sum.
    if "$verus" "$@" >"$log.one" 2>&1; then rc=0; else rc=$?; fi
    cat "$log.one"
    cat "$log.one" >>"$log"
    rm -f "$log.one"
    return $rc
}

# library NAME: verify, compile and export crates/NAME for the crates after it.
library() {
    name=$1; shift
    crate=$(echo "$name" | tr - _)
    run --crate-type=lib --crate-name "$crate" "crates/$name/src/lib.rs" \
        --export "$out/$crate.vir" --compile --out-dir "$out" "$@"
}
# What a crate that uses crates/NAME passes.
using() {
    crate=$(echo "$1" | tr - _)
    echo "--import $crate=$out/$crate.vir --extern $crate=$out/lib$crate.rlib -L dependency=$out"
}

library sd-verified "$@"
# shellcheck disable=SC2046
library sd-unit-file $(using sd-verified) "$@"
# shellcheck disable=SC2046
run --crate-type=lib --crate-name sd_oxide_ffi crates/sd-oxide-ffi/src/lib.rs \
    $(using sd-verified) $(using sd-unit-file) "$@"

# shellcheck disable=SC2046
run --crate-type=lib --crate-name sd_libsystemd crates/libsystemd/src/lib.rs \
    $(using sd-verified) $(using sd-unit-file) "$@"

awk '/^verification results::/ { v += $3; e += $5; n++ }
     END { printf "verification results:: %d verified, %d errors (%d crates)\n", v, e, n }' "$log"
