#!/bin/sh
# SPDX-License-Identifier: LGPL-2.1-or-later
# Builds a crate of exported C functions and turns its static library into
# one relocatable object for systemd's build: called by
# src/basic/meson.build (crates/sd-oxide-ffi, for libbasic) and by
# src/libsystemd/meson.build (crates/libsystemd, for libsystemd) when the
# build is configured with -Dsd-oxide=true.
#
#   build-ffi-object.sh OUTPUT.o DEPFILE CARGO_TARGET_DIR [sd-oxide-ffi|libsystemd [NAME=VALUE...]]
#
# The object has the members of the static library that the exported
# functions need (the shims, the ports, parts of Rust's std), linked with
# `ld -r`, and then only the exported C functions
# (tools/ffi-symbols.sh, tools/libsystemd-symbols.sh) are left global: nothing of Rust's runtime shows
# in libsystemd-shared's symbol table or can clash with another object.
# The script fails if an exported function is missing from the object.
# NAME=VALUE go into the environment of the compiler: the options of the
# build that the Rust has to know (crates/libsystemd/src/paths.rs).
set -eu
out=$1
depfile=$2
target=$3
crate=${4:-sd-oxide-ffi}
if [ $# -gt 4 ]; then
    shift 4
    for option; do export "${option?}"; done
fi
case $crate in
    sd-oxide-ffi) libname=libsd_oxide_ffi symbols=ffi-symbols.sh ;;
    libsystemd) libname=libsd_libsystemd symbols=libsystemd-symbols.sh ;;
    *) echo "build-ffi-object.sh: unknown crate $crate" >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
root=$here/..
CARGO=${CARGO:-cargo}
LD=${LD:-ld}
OBJCOPY=${OBJCOPY:-objcopy}
NM=${NM:-nm}

"$CARGO" build --quiet --release --locked -p "$crate" \
    --manifest-path "$root/Cargo.toml" --target-dir "$target" ${CARGO_BUILD_JOBS:+-j"$CARGO_BUILD_JOBS"}
lib=$target/release/$libname.a

"$here/$symbols" > "$out.symbols"
# Only the members that the exported functions need: the library also has
# parts of Rust's runtime nothing here calls, and some of those want libm,
# which not every program of systemd links.
"$LD" -r $(sed 's/^/-u /' "$out.symbols") "$lib" -o "$out.tmp"
"$OBJCOPY" --keep-global-symbols="$out.symbols" "$out.tmp" "$out"
rm -f "$out.tmp"

"$NM" --defined-only -g "$out" | awk '{ print $3 }' | sort > "$out.defined"
if ! cmp -s "$out.symbols" "$out.defined"; then
    echo "build-ffi-object.sh: the object's global symbols are not the exported functions:" >&2
    diff "$out.symbols" "$out.defined" >&2 || true
    exit 1
fi

# cargo's depfile names the library; ninja wants the object.
sed "s|^[^:]*:|$out:|" "$target/release/$libname.d" > "$depfile"
