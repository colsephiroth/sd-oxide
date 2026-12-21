#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #16: `systemctl show UNIT` fails as a whole when the
# unit has StateDirectoryAccounting=yes (or a quota) and its state directory
# cannot be queried, for example because the unit has never run.
#
#   16-show-quota-usage.sh BUILD_DIR
#
# Route: the property is only served by a manager, so this compiles
# harness/user-manager.c (a manager in test mode that starts nothing) against
# BUILD_DIR and reads it with BUILD_DIR's stock systemctl.
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"
systemctl=$(find_bin systemctl)
build_harness

cat > "$units/acct.service" <<'UNIT'
[Service]
ExecStart=/bin/true
StateDirectory=acct
StateDirectoryAccounting=yes
UNIT
cat > "$units/plain.service" <<'UNIT'
[Service]
ExecStart=/bin/true
StateDirectory=plain
UNIT
show "$units/acct.service" "$units/plain.service"
start_harness acct.service plain.service

say "control: the same unit without StateDirectoryAccounting=, never started"
run "$systemctl" --user show plain.service -p LoadState -p ActiveState -p StateDirectory -p StateDirectoryQuotaUsage
[ "$status" -eq 0 ] || die "the control unit cannot be shown; the harness does not work with this build"
control=$out

say "the unit with StateDirectoryAccounting=yes, never started; its state directory does not exist:"
run ls -d "$XDG_STATE_HOME/acct"
run "$systemctl" --user show acct.service
all_status=$status all_out=$out
run "$systemctl" --user show acct.service -p LoadState -p ActiveState
two_status=$status
run "$systemctl" --user show acct.service -p StateDirectoryQuotaUsage
say "systemctl status reads all properties too:"
run "$systemctl" --user status plain.service
run "$systemctl" --user status acct.service

say "the same once the directory exists (file system: $(stat -f -c %T "$scratch"))"
mkdir -p "$XDG_STATE_HOME/acct"
run "$systemctl" --user show acct.service -p LoadState -p StateDirectoryQuotaUsage

case $control in
*LoadState=loaded*) ;;
*) die "unexpected output for the control unit" ;;
esac
if [ "$all_status" -ne 0 ] && [ "$two_status" -ne 0 ]; then
        say "present: no property of acct.service can be shown, not even LoadState"
        verdict present
elif [ "$all_status" -eq 0 ] && [ "$two_status" -eq 0 ] && [[ $all_out == *LoadState=loaded* ]]; then
        verdict absent
fi
die "mixed outcome, read the transcript"
