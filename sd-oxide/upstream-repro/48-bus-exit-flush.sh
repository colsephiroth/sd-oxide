#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #48: an event loop that is told to exit flushes its bus
# connection first, and sd_bus_flush() waits for a connection that is still
# authenticating. If the peer never accepts, SIGTERM has no effect for 90 s.
#
#   48-bus-exit-flush.sh BUILD_DIR      (takes a minute and a half)
#
# Route: a harness (harness/bus-exit-flush.c) that uses the public interface
# of the build's libsystemd.so.0.
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"

lib=$build/libsystemd.so.0
[ -e "$lib" ] || die "libsystemd.so.0 not built in $build"
say "building harness/bus-exit-flush.c against libsystemd.so.0"
"${CC:-cc}" "$repro_dir/harness/bus-exit-flush.c" "$lib" "-Wl,-rpath,$build" -o "$scratch/bus-exit-flush" ||
        die "the harness does not link against this build"

seconds() { printf '%s\n' "$out" | sed -n 's/^sd_event_loop() = 0 after \([0-9]*\) s$/\1/p'; }

say "control: the same with sd_bus_set_close_on_exit(bus, false)"
run "$scratch/bus-exit-flush" no-flush
s=$(seconds)
[ -n "$s" ] && [ "$s" -lt 5 ] || die "the control did not end at once"

say "the case: SIGTERM is pending when the loop starts, the peer listens and does not accept"
run timeout 200 "$scratch/bus-exit-flush"
s=$(seconds)
[ -n "$s" ] || die "unexpected output, read the transcript"
[ "$s" -lt 5 ] || verdict present
verdict absent
