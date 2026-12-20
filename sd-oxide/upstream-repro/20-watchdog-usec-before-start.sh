#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #20: the D-Bus property WatchdogUSec of a service that
# is loaded but has not been started reads "infinity", whatever WatchdogSec=
# says (30s, or nothing at all, which is 0 once the service runs).
#
#   20-watchdog-usec-before-start.sh BUILD_DIR
#
# Route: the property is only served by a manager, so this compiles
# harness/user-manager.c (a manager in test mode that starts nothing) against
# BUILD_DIR and reads it with BUILD_DIR's stock systemctl. The value the
# manager parsed is taken from the dump of `systemd --user --test`.
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"
systemctl=$(find_bin systemctl)
build_harness

cat > "$units/wd.service" <<'UNIT'
[Service]
ExecStart=/bin/true
WatchdogSec=30
TimeoutStartSec=40
UNIT
cat > "$units/nowd.service" <<'UNIT'
[Service]
ExecStart=/bin/true
UNIT
printf '[Unit]\nWants=wd.service nowd.service\n' > "$units/default.target"
show "$units/wd.service" "$units/nowd.service"

say "what the manager parsed, from its own dump:"
dump_lines wd.service 'Unit Load State|WatchdogSec|TimeoutStartSec'
[[ $out == *"WatchdogSec: 30s"* ]] || die "the dump does not have WatchdogSec: 30s"

start_harness wd.service nowd.service
say "the same unit over D-Bus, loaded and never started (TimeoutStartUSec as the control):"
run "$systemctl" --user show wd.service -p LoadState -p ActiveState -p TimeoutStartUSec -p WatchdogUSec
[ "$status" -eq 0 ] || die "systemctl show failed"
wd=$out
say "a service without WatchdogSec=, for which a started service reports 0:"
run "$systemctl" --user show nowd.service -p LoadState -p ActiveState -p WatchdogUSec
[ "$status" -eq 0 ] || die "systemctl show failed"

[[ $wd == *LoadState=loaded* && $wd == *TimeoutStartUSec=40s* ]] || die "unexpected output for the control property"
case $wd in
*WatchdogUSec=infinity*) verdict present ;;
*WatchdogUSec=30s*)      verdict absent ;;
esac
die "unexpected WatchdogUSec, read the transcript"
