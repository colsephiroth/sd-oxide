#!/bin/sh
# SPDX-License-Identifier: LGPL-2.1-or-later
# Builds sd-oxide-libsystemd-driver from libsystemd-driver.c.
#
#   build-libsystemd-driver.sh OUTPUT [LIBDIR]
#
# The program is linked against the libsystemd.so.0 in LIBDIR (default: the
# Rust one, target/libsystemd, built first if it is not there), which has
# only a part of the functions: linking shows that the driver needs nothing
# else. Which library it runs on is decided when it starts, by
# LD_LIBRARY_PATH: the directory of a v263 build for upstream's, LIBDIR
# for ours. -rdynamic: the library's calls of sendmsg() and a few others
# have to find the driver's own (see "sd-journal" in libsystemd-driver.c).
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$here/../..
out=$1
libdir=${2:-$root/target/libsystemd}
[ -e "$libdir/libsystemd.so" ] || "$here/../build-libsystemd.sh" "$libdir" >/dev/null
${CC:-cc} -O1 -g -Wall -Wextra -Wno-format-zero-length -Wno-nonnull -I "$root/../src/systemd" \
    "$here/libsystemd-driver.c" -o "$out" -rdynamic -L "$libdir" -lsystemd
