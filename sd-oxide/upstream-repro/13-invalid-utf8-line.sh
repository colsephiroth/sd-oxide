#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #13: one line that is not valid UTF-8 anywhere in a
# unit file is logged as "String is not UTF-8 clean, ignoring assignment",
# but parse_line() returns the -EINVAL of that log call and the whole unit
# fails to load.
#
#   13-invalid-utf8-line.sh BUILD_DIR_OR_PREFIX
#
# Route: stock binaries only (`systemd-analyze --user verify`, and the dump
# of `systemd --user --test` for the load state).
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"
analyze=$(find_bin systemd-analyze)

printf '[Unit]\nDescription=caf\xe9\n[Service]\nExecStart=/bin/true\n' > "$units/latin1.service"
printf '[Unit]\nDescription caf\xc3\xa9\nnonsense\n[Service]\nExecStart=/bin/true\n' > "$units/control.service"
printf '[Unit]\nWants=latin1.service control.service\n' > "$units/default.target"
show "$units/latin1.service" "$units/control.service"
say "M-i is the byte 0xe9, e acute in ISO 8859-1; M-CM-) is the same letter in UTF-8."

say "control: lines that parse_line() cannot use are ignored one by one, the unit loads"
run "$analyze" --user verify control.service
ctl_status=$status ctl_out=$out
say "a line that is not valid UTF-8:"
run "$analyze" --user verify latin1.service
bad_status=$status bad_out=$out

say "load states:"
dump_lines control.service 'Unit Load State|Command Line'
ctl_dump=$out
dump_lines latin1.service 'Unit Load State|Command Line'
bad_dump=$out

[ "$ctl_status" -eq 0 ] && [[ $ctl_out == *"Missing '=', ignoring line."* ]] &&
        [[ $ctl_dump == *"Unit Load State: loaded"* ]] || die "the control did not behave as expected"
[[ $bad_out == *"latin1.service:2: String is not UTF-8 clean, ignoring assignment"* ]] ||
        die "no message about UTF-8 for line 2"
if [ "$bad_status" -ne 0 ] && [[ $bad_out == *"failed to load properly"* ]] &&
   [[ $bad_dump == *"Unit Load State: error"* ]]; then
        say "present: the message says the assignment is ignored, the unit's load state is error"
        verdict present
elif [ "$bad_status" -eq 0 ] && [[ $bad_dump == *"Unit Load State: loaded"* ]]; then
        verdict absent
fi
die "mixed outcome, read the transcript"
