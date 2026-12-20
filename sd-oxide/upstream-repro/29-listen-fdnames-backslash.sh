#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #29: a backslash is a valid character of a file
# descriptor name (fdname_is_valid()), but sd_listen_fds_with_names() splits
# $LISTEN_FDNAMES with extract_first_word() without EXTRACT_RETAIN_ESCAPE:
# the service gets the name without the backslash, and no names at all
# (-EINVAL) if the name ends in one.
#
#   29-listen-fdnames-backslash.sh BUILD_DIR
#
# Route: the build's systemd-socket-activate with --fdname=, starting a
# harness (harness/listen-names.c) that prints what
# sd_listen_fds_with_names() of the build's libsystemd.so.0 returns.
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"

activate=$(find_bin systemd-socket-activate)
lib=$build/libsystemd.so.0
[ -e "$lib" ] || die "libsystemd.so.0 not built in $build"
say "building harness/listen-names.c against libsystemd.so.0"
"${CC:-cc}" "$repro_dir/harness/listen-names.c" "$lib" "-Wl,-rpath,$build" -o "$scratch/listen-names" ||
        die "the harness does not link against this build"

port=$((20000 + $$ % 20000))
# activate FDNAME [second]: one connection to the first socket starts the harness.
activate() {
        local q listen=(-l "127.0.0.1:$port") pid i
        [ $# -lt 2 ] || listen+=(-l "127.0.0.1:$((port + 1))")
        q=$(printf ' %q' "--fdname=$1")
        echo "\$ systemd-socket-activate ${listen[*]}$q \$S/listen-names   # and one connection to port $port"
        "$activate" "${listen[@]}" "--fdname=$1" "$scratch/listen-names" > "$scratch/out" 2> "$scratch/err" &
        pid=$!
        for i in $(seq 1 100); do
                if (exec 3<>"/dev/tcp/127.0.0.1/$port") 2>/dev/null; then
                        break
                fi
                kill -0 "$pid" 2>/dev/null || break
                sleep 0.05
        done
        status=0
        wait "$pid" || status=$?
        out=$(cat "$scratch/out")
        grep -v '^Listening on\|^Communication attempt\|^Execing' "$scratch/err" | sed "s|$scratch|\$S|g" || :
        printf '%s\n' "$out"
        echo "[exit status $status]"
        port=$((port + 2))
}

say "control: two sockets with the names web and db"
activate web:db second
[[ $out == *'name of fd 3: "web"'* && $out == *'name of fd 4: "db"'* ]] || die "the control did not get its two names"

say "the case: the name a\\b, and the name ab\\ (both valid: systemd-socket-activate takes them)"
activate 'a\b'
middle=$out
activate 'ab\'
last=$out
if [[ $middle == *'name of fd 3: "ab"'* && $last == *"sd_listen_fds_with_names() = -22"* ]]; then
        verdict present
elif [[ $middle == *'name of fd 3: "a\b"'* && $last == *'name of fd 3: "ab\"'* ]]; then
        verdict absent
fi
die "unexpected results, read the transcript"
