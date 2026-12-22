#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #8: with --root=, the unit search directories get the
# root put in front and are then opened as plain paths
# (unit_file_build_name_map() chases them with root NULL and opendir()s
# them). An absolute symlink on the way is therefore followed on the host,
# not below the root: `systemd-analyze --root=ROOT verify` reads a unit
# file that is not in ROOT.
#
#   08-root-symlink-leaves-root.sh BUILD_DIR_OR_PREFIX
#
# Route: stock binaries only (`systemd-analyze --system --root= verify`,
# and `systemctl --root= is-enabled` for the comparison at the end).
#
# Nothing outside the scratch directory is read or written: the "host"
# directory the symlinks lead to is $S/host/units, and the directory the
# same absolute path names below the root is $S/rootN$S/host/units.
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"
analyze=$(find_bin systemd-analyze)
systemctl=$(find_bin systemctl)
# The roots have their own unit directories; nothing is to come from
# $SYSTEMD_UNIT_PATH.
unset SYSTEMD_UNIT_PATH

host=$scratch/host/units
mkdir -p "$host"
printf '[Service]\nExecStart=/bin/true\nReadOutsideTheRoot=1\n' > "$host/probe.service"

# make_root N: a root with /bin/true and, at the absolute path of the host
# directory, a directory of its own with another probe.service.
make_root() {
        local root=$scratch/root$1
        mkdir -p "$root/bin" "$root/etc/systemd" "$root/usr/lib/systemd/system" "$root$host"
        : > "$root/bin/true"
        chmod +x "$root/bin/true"
        printf '[Service]\nExecStart=/bin/true\nReadBelowTheRoot=1\n' > "$root$host/probe.service"
        echo "$root"
}

say "the two unit files. They differ in a key the parser does not know, so its warning says which one was read."
say "outside every root:"
show "$host/probe.service"
root1=$(make_root 1)
say "below each root, at the same absolute path (\$S/rootN\$S/host/units/probe.service):"
show "$root1$host/probe.service"

say "control: /etc/systemd/system of the root is a relative symlink to that directory of the root"
ln -s "../..$host" "$root1/etc/systemd/system"
run readlink "$root1/etc/systemd/system"
run "$analyze" --system --root="$root1" verify probe.service
ctl_out=$out

say "the same with an absolute symlink, which below the root (after chroot, say) names the same directory:"
root2=$(make_root 2)
ln -s "$host" "$root2/etc/systemd/system"
run readlink "$root2/etc/systemd/system"
run "$analyze" --system --root="$root2" verify probe.service
abs_out=$out

say "for comparison, not part of the verdict: the unit file itself as an absolute symlink, in a real directory of the root."
say "link.service leads to a file that is there both outside and below the root, below.service to one that is only below the root."
root3=$(make_root 3)
mkdir "$root3/etc/systemd/system"
printf '[Service]\nExecStart=/bin/true\nReadBelowTheRoot=1\n' > "$root3$host/below.service"
ln -s "$host/probe.service" "$root3/etc/systemd/system/link.service"
ln -s "$host/below.service" "$root3/etc/systemd/system/below.service"
run "$analyze" --system --root="$root3" verify link.service
run "$analyze" --system --root="$root3" verify below.service
say "systemctl's install code (src/shared/install.c) follows the same symlink below the root:"
run "$systemctl" --root="$root3" is-enabled below.service
say "and for the directory symlinks of the control and of the bug it says:"
printf '[Install]\nWantedBy=below.target\n' >> "$root1$host/probe.service"
printf '[Install]\nWantedBy=below.target\n' >> "$root2$host/probe.service"
say "(probe.service below the roots now has an [Install] section, so it reads as disabled; the one outside has none and reads as static)"
run "$systemctl" --root="$root1" is-enabled probe.service
run "$systemctl" --root="$root2" is-enabled probe.service

[[ $ctl_out == *"Unknown key 'ReadBelowTheRoot'"* ]] && [[ $ctl_out != *ReadOutsideTheRoot* ]] ||
        die "the control did not read the unit file below the root"
if [[ $abs_out == *"Unknown key 'ReadOutsideTheRoot'"* ]] && [[ $abs_out != *ReadBelowTheRoot* ]]; then
        verdict present
elif [[ $abs_out == *"Unknown key 'ReadBelowTheRoot'"* ]] && [[ $abs_out != *ReadOutsideTheRoot* ]]; then
        verdict absent
fi
die "mixed outcome, read the transcript"
