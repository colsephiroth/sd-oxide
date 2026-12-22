#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #47: sd_seat_get_sessions() allocates room for as many
# user ids as the seat's SESSIONS= has words and then stores one for every
# word of UIDS=, before it compares the two numbers. A seat file with more
# words in UIDS= than in SESSIONS= makes it write past the allocation.
#
#   47-seat-get-sessions-uids-overflow.sh BUILD_DIR
#
# Route: tools/oracle/login-oracle.c, linked against the build's
# libsystemd.so.0, which calls the public function with the library's
# fopen() redirected from /run/systemd to the scratch directory. The real
# /run/systemd/seats is written by logind and cannot be replaced without
# root.
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"

[ -e "$build/libsystemd.so.0" ] || die "no libsystemd.so.0 in $build"
say "building tools/oracle/login-oracle.c against libsystemd.so.0"
"$repro_dir/../tools/oracle/build-login-oracle.sh" "$build" "$scratch/login-oracle" > /dev/null ||
        die "the oracle does not link against this build"

mkdir -p "$scratch/tree/seats"
root=$(printf %s "$scratch/tree" | od -An -tx1 | tr -d ' \n')
# seat0, in hex; "lun" asks for the sessions, the user ids and their number.
printf 'root %s\nseat_get_sessions 7365617430 lun\n' "$root" > "$scratch/commands"

try() { # SESSIONS UIDS
        printf 'SESSIONS=%s\nUIDS=%s\n' "$1" "$2" > "$scratch/tree/seats/seat0"
        echo "--- tree/seats/seat0: SESSIONS= has $(wc -w <<< "$1") words, UIDS= has $(wc -w <<< "$2")"
        run sh -c "'$scratch/login-oracle' < '$scratch/commands'"
}

say "controls: as many user ids as sessions, and fewer"
try "c1 c2" "1000 1001"
[[ $status == 0 && $out == *"2 l=6331,6332 U=1000,1001 n=2" ]] || die "two sessions and two user ids were not returned"
try "c1 c2" "1000"
[[ $status == 0 && $out == *$'\n'"-117" ]] || die "fewer user ids than sessions did not give -EUCLEAN"

say "the case: one session and 200 user ids, 796 bytes more than the 4 allocated"
try "c1" "$(printf '1000 %.0s' $(seq 200))"
if [[ $status == 0 && $out == *$'\n'"-117" ]]; then
        # The numbers were compared before anything was stored.
        verdict absent
elif [[ $status -ge 128 ]]; then
        say "the process was killed by signal $((status - 128)): the C library found its heap overwritten"
        verdict present
fi
die "unexpected results, read the transcript"
