#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #19: a PIDFile= path that path_simplify_and_warn()
# refuses (below /proc, /sys or /dev, or not normalized) is logged as
# "ignoring", but config_parse_pid_file() returns the error, and the whole
# unit fails to load. Every other path setting ignores the line.
#
#   19-pidfile-refused-path.sh BUILD_DIR_OR_PREFIX
#
# Route: stock binaries only (`systemd-analyze --user verify`, and the dump
# of `systemd --user --test` for the load state).
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"
analyze=$(find_bin systemd-analyze)

cat > "$units/pid.service" <<'UNIT'
[Service]
Type=forking
ExecStart=/bin/true
PIDFile=/proc/foo
UNIT
cat > "$units/pid2.service" <<'UNIT'
[Service]
Type=forking
ExecStart=/bin/true
PIDFile=/run/a/../foo.pid
UNIT
cat > "$units/sibling.service" <<'UNIT'
[Service]
ExecStart=/bin/true
ReadWritePaths=/run/a/../b
ExecSearchPath=/run/a/../b
UNIT
printf '[Unit]\nWants=pid.service pid2.service sibling.service\n' > "$units/default.target"
show "$units/pid.service" "$units/pid2.service" "$units/sibling.service"

say "control: other path settings with a refused path; each line is ignored, the unit loads"
run "$analyze" --user verify sibling.service
sib_status=$status sib_out=$out
say "PIDFile= with a refused path:"
run "$analyze" --user verify pid.service
pid_status=$status pid_out=$out
run "$analyze" --user verify pid2.service
pid2_out=$out

say "load states:"
dump_lines sibling.service 'Unit Load State'
sib_dump=$out
dump_lines pid.service 'Unit Load State'
pid_dump=$out
dump_lines pid2.service 'Unit Load State'

[ "$sib_status" -eq 0 ] && [[ $sib_out == *"ReadWritePaths= path is not normalized, ignoring"* ]] &&
        [[ $sib_dump == *"Unit Load State: loaded"* ]] || die "the control did not behave as expected"
[[ $pid_out == *"sibling.service"* ]] && die "unexpected output"
[[ $pid_out == *"pid.service:4: PIDFile= path is below API VFS, ignoring"* ]] ||
        [[ $pid_dump == *"Unit Load State: loaded"* ]] || die "PIDFile=/proc/foo gave no known message"
if [ "$pid_status" -ne 0 ] && [[ $pid_out == *"failed to load properly"* ]] &&
   [[ $pid2_out == *"failed to load properly"* ]] && [[ $pid_dump == *"Unit Load State: error"* ]]; then
        say "present: the message says the line is ignored, the unit's load state is error"
        verdict present
elif [ "$pid_status" -eq 0 ] && [[ $pid_dump == *"Unit Load State: loaded"* ]]; then
        verdict absent
fi
die "mixed outcome, read the transcript"
