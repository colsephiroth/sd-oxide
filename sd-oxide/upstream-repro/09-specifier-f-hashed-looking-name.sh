#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #9: unit_name_is_hashed() looks only at the last 17
# characters of the prefix ("_" and sixteen lowercase hex digits), not at
# the length, so a short ordinary name such as
# backup_0123456789abcdef.service counts as a shortened long name, and
# unit_name_to_path() refuses it with ENAMETOOLONG: %f fails, and a mount
# unit of that shape cannot derive its mount point.
#
#   09-specifier-f-hashed-looking-name.sh BUILD_DIR_OR_PREFIX
#
# Route: stock binaries only (`systemd-analyze --user verify`,
# `systemd-escape`, and the dump of `systemd --user --test`).
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"
analyze=$(find_bin systemd-analyze)
escape=$(find_bin systemd-escape)

for n in backup_0123456789abcdef backup_0123456789abcdeg; do
        printf '[Service]\nExecStart=/bin/echo %%f\n' > "$units/$n.service"
        printf '[Mount]\nWhat=tmpfs\nType=tmpfs\n' > "$units/mnt-$n.mount"
done
for n in local-fs.target local-fs-pre.target umount.target; do
        printf '[Unit]\nDescription=%s\n' "$n" > "$units/$n"
done
printf '[Unit]\nWants=backup_0123456789abcdef.service backup_0123456789abcdeg.service\n' > "$units/default.target"
show "$units/backup_0123456789abcdef.service" "$units/mnt-backup_0123456789abcdef.mount"
say "backup_0123456789abcdeg.service and mnt-backup_0123456789abcdeg.mount are the same files; g is not a hex digit."

say "the names are what systemd-escape makes of these paths, 31 and 33 characters long (the limit is 255):"
run "$escape" --path --suffix=service /backup_0123456789abcdef
run "$escape" --path --suffix=mount /mnt/backup_0123456789abcdef

say "control: the name that does not end in sixteen hex digits"
run "$analyze" --user verify backup_0123456789abcdeg.service
ctl_status=$status
run "$analyze" --user verify mnt-backup_0123456789abcdeg.mount
ctlm_status=$status
say "the name that does:"
run "$analyze" --user verify backup_0123456789abcdef.service
svc_status=$status svc_out=$out
run "$analyze" --user verify mnt-backup_0123456789abcdef.mount
mnt_status=$status mnt_out=$out

say "what the manager made of ExecStart=/bin/echo %f:"
dump_lines backup_0123456789abcdeg.service 'Unit Load State|Command Line'
ctl_dump=$out
dump_lines backup_0123456789abcdef.service 'Unit Load State|Command Line'
svc_dump=$out

[ "$ctl_status" -eq 0 ] && [ "$ctlm_status" -eq 0 ] &&
        [[ $ctl_dump == *"Command Line: /bin/echo /backup_0123456789abcdeg"* ]] ||
        die "the control did not behave as expected"
if [[ $svc_out == *"Failed to resolve unit specifiers in '%f': File name too long"* ]] &&
   [ "$mnt_status" -ne 0 ] && [[ $mnt_out == *"File name too long"* ]]; then
        verdict present
elif [ "$svc_status" -eq 0 ] && [ "$mnt_status" -eq 0 ] &&
     [[ $svc_dump == *"Command Line: /bin/echo /backup_0123456789abcdef"* ]]; then
        verdict absent
fi
die "mixed outcome, read the transcript"
