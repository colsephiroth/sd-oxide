#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# Build tools/oracle/login-oracle.c against the libsystemd.so.0 of a
# systemd v263 build directory. It uses the library's public interface
# only, so it needs no flags of the build.
#
#   tools/oracle/build-login-oracle.sh BUILD_DIR OUTPUT
#
# BUILD_DIR is a meson build directory of the v263 tree with
# libsystemd.so.0 in it. The binary finds the library there through its
# runpath. The test also runs it with another libsystemd.so.0 through
# LD_LIBRARY_PATH, which comes before a runpath (DT_RUNPATH) but not before
# an rpath (DT_RPATH), and the linker's default differs: hence
# --enable-new-dtags.
set -eu
build=$(cd "${1:?usage: $0 BUILD_DIR OUTPUT}" && pwd)
out=${2:?usage: $0 BUILD_DIR OUTPUT}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$(dirname "$out")"
[ -e "$build/libsystemd.so.0" ] || { echo "$0: no libsystemd.so.0 in $build" >&2; exit 1; }

# -rdynamic: the program's fopen64() and the rest have to be in its dynamic
# symbol table for the library's calls to reach them.
${CC:-cc} -O1 -g -Wall -Wextra -Wno-deprecated-declarations -rdynamic -I "$here/../../../src/systemd" \
    "$here/login-oracle.c" -o "$out.new" "-Wl,--enable-new-dtags,-rpath,$build" "$build/libsystemd.so.0"
mv "$out.new" "$out"
echo "$out"
