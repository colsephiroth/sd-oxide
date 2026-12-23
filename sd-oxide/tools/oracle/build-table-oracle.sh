#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# Builds tools/oracle/table-oracle.c against the libsystemd-shared of a
# systemd v263 build directory, with the compiler flags upstream uses for
# src/shared/format-table.c (taken from compile_commands.json), which is
# part of that same library. The build must be one without -Dsd-oxide=true.
#
#   tools/oracle/build-table-oracle.sh BUILD_DIR [OUTPUT]
#
# OUTPUT defaults to BUILD_DIR/sd-oxide-table-oracle. Nothing in BUILD_DIR
# is built or changed; the binary finds the library through its rpath.
# SD_ORACLE_NO_NINJA is accepted and ignored (this oracle never relinks).
set -eu
build=$(cd "${1:?usage: $0 BUILD_DIR [OUTPUT]}" && pwd)
out=${2:-$build/sd-oxide-table-oracle}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$(dirname "$out")"
out=$(cd "$(dirname "$out")" && pwd)/$(basename "$out")

shared=$(cd "$build" && echo src/shared/libsystemd-shared-*.so)
[ -e "$build/$shared" ] || { echo "$0: no libsystemd-shared in $build" >&2; exit 1; }

flags=$(python3 - "$build" <<'PY'
import json, shlex, sys
build = sys.argv[1]
for e in json.load(open(build + "/compile_commands.json")):
    if e["file"].endswith("src/shared/format-table.c"):
        args = e.get("arguments") or shlex.split(e["command"])
        keep, skip = [], False
        for a in args[1:]:
            if skip:
                skip = False
                continue
            if a in ("-o", "-MF", "-MQ", "-MT"):
                skip = True
                continue
            if a in ("-c", "-MD") or a.endswith("format-table.c"):
                continue
            keep.append(a)
        print(e["directory"])
        print(shlex.join(keep))
        break
else:
    sys.exit("format-table.c not found in compile_commands.json")
PY
)
dir=$(printf '%s\n' "$flags" | sed -n 1p)
cflags=$(printf '%s\n' "$flags" | sed -n 2p)

cd "$dir"
# shellcheck disable=SC2086
eval cc $cflags -c "$here/table-oracle.c" -o "$out.o"
cc "$out.o" "-Wl,-rpath,$build/src/shared" "$build/$shared" -o "$out.new"
mv "$out.new" "$out"
rm -f "$out.o"
echo "$out"
