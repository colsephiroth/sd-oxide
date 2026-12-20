#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #21: `systemd-analyze verify` takes every argument with
# a colon as FILE:ALIAS and copies FILE. A unit name with a colon in it
# (systemd-backlight@backlight:acpi_video0.service is one the backlight
# rules really make) is split the same way, the copy fails, and the command
# ends with "Couldn't process aliases" without naming the argument and
# without looking at the other units on the command line.
#
#   21-verify-colon-in-unit-name.sh BUILD_DIR_OR_PREFIX
#
# Route: stock binaries only (`systemd-analyze --user verify`).
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"
analyze=$(find_bin systemd-analyze)

printf '[Service]\nExecStart=/bin/true\nNoSuchKey=1\n' > "$units/a.service"
printf '[Service]\nExecStart=/bin/echo %%i\n' > "$units/t@.service"
show "$units/a.service" "$units/t@.service"

say "control: an instance without a colon; a.service is looked at (its unknown key is reported)"
run "$analyze" --user verify a.service t@backlight-acpi_video0.service
ctl_out=$out
say "an instance with a colon in its name, alone and next to a.service:"
run "$analyze" --user verify t@backlight:acpi_video0.service
one_status=$status one_out=$out
run "$analyze" --user verify a.service t@backlight:acpi_video0.service
two_status=$status two_out=$out

[[ $ctl_out == *"a.service:3: Unknown key"* ]] || die "the control did not report a.service's unknown key"
if [ "$one_status" -ne 0 ] && [ "$two_status" -ne 0 ] &&
   [[ $two_out == "Couldn't process aliases: No such file or directory" ]] && [[ $one_out == "$two_out" ]]; then
        say "present: neither unit was looked at, and the message does not say which argument it is about"
        verdict present
elif [ "$one_status" -eq 0 ] && [[ $two_out == *"a.service:3: Unknown key"* ]]; then
        verdict absent
fi
die "mixed outcome, read the transcript"
