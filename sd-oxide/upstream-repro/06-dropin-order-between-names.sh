#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #6: when two names of one unit (an alias, or the
# template of an instance) each have a drop-in of the same file name, which
# of them is used changes from one run of the same command to the next:
# unit_file_find_dropin_dirs() walks the set of names in hash order, and the
# hash seed is random per process.
#
#   06-dropin-order-between-names.sh BUILD_DIR_OR_PREFIX
#
# Route: stock binaries only. The manager is `systemd --user --test`, which
# loads the units, starts nothing and dumps what it loaded; `systemctl
# --global cat` reads the unit files itself, without a manager. Each command
# is run 40 times.
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"
systemctl=$(find_bin systemctl)
systemd=$(find_bin systemd)
runs=40

# Two directories on the unit path, standing for /etc/systemd/system and
# /run/systemd/system.
mkdir -p "$scratch/run-units"
export SYSTEMD_UNIT_PATH=$units:$scratch/run-units

# a.service with the aliases b.service and c.service; the two aliases each
# have a 10-x.conf.
printf '[Service]\nExecStart=/bin/true\n' > "$units/a.service"
ln -s a.service "$units/b.service"
ln -s a.service "$units/c.service"
for n in b c; do
        mkdir "$units/$n.service.d"
        printf '[Unit]\nDescription=drop-in of %s.service\n' "$n" > "$units/$n.service.d/10-x.conf"
done
# No symlink: the instance t@zz.service has the names t@zz.service and
# t@.service. Its own drop-in directory is in the first directory of the
# path, the template's in the second, each with a 50-z.conf.
printf '[Service]\nExecStart=/bin/true\n' > "$units/t@.service"
mkdir "$units/t@zz.service.d" "$scratch/run-units/t@.service.d"
printf '[Unit]\nDescription=drop-in of the instance, first directory\n' > "$units/t@zz.service.d/50-z.conf"
printf '[Unit]\nDescription=drop-in of the template, second directory\n' > "$scratch/run-units/t@.service.d/50-z.conf"
printf '[Unit]\nWants=a.service t@zz.service\n' > "$units/default.target"

say "SYSTEMD_UNIT_PATH=\$S/units:\$S/run-units"
run find "$units" "$scratch/run-units" -mindepth 1 -name '[abct]*' '(' -type l -printf '%p -> %l\n' -o -print ')'
run grep -r Description= "$units/b.service.d" "$units/c.service.d" "$units/t@zz.service.d" "$scratch/run-units"

say "one run, to show the output:"
run "$systemctl" --global cat b.service
[ "$status" -eq 0 ] || die "systemctl --global cat does not work here"
[[ $out == *"10-x.conf"* ]] || die "no drop-in in the output"

tally_cat() {
        local i o all=
        echo "\$ for i in \$(seq $runs); do \$BUILD/${systemctl#"$build"/} --global cat $1 | grep '^Description='; done | sort | uniq -c"
        for i in $(seq $runs); do
                o=$("$systemctl" --global cat "$1" 2>&1 | grep '^Description=') || die "run $i printed no Description="
                all+=$o$'\n'
        done
        printf '%s' "$all" | sort | uniq -c
        distinct=$(printf '%s' "$all" | sort -u | wc -l)
}

tally_manager() {
        local i o all=
        echo "\$ for i in \$(seq $runs); do \$BUILD/${systemd#"$build"/} --user --test | sed -n '/→ Unit $1:/,/Description:/p' | tail -n1; done | sort | uniq -c"
        for i in $(seq $runs); do
                o=$("$systemd" --user --test 2>&1 | sed -n "/→ Unit $1:/,/Description:/p" | tail -n1)
                [[ $o == *Description:* ]] || die "run $i printed no Description:"
                all+=$o$'\n'
        done
        printf '%s' "$all" | sort | uniq -c
        distinct=$(printf '%s' "$all" | sort -u | wc -l)
}

say "case 1, the manager: a.service, whose aliases b.service and c.service each have a 10-x.conf"
tally_manager a.service
d1=$distinct
say "control, the manager: an instance and its template each have a 50-z.conf; the instance's wins every time"
tally_manager t@zz.service
[ "$distinct" -eq 1 ] || say "(not stable either)"
say "case 2, systemctl without a manager, the same instance: systemd.unit(5) has the instance's directory first"
tally_cat t@zz.service
d2=$distinct
say "case 3, systemctl without a manager, the aliases of case 1"
tally_cat b.service
d3=$distinct

if [ "$d1" -gt 1 ] || [ "$d2" -gt 1 ] || [ "$d3" -gt 1 ]; then
        say "present: the same command gave $d1, $d2 and $d3 different answers in $runs runs"
        verdict present
fi
say "absent: $runs runs of each command gave one answer"
verdict absent
