#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# Run every reproducer in this directory against one systemd build and print
# a summary table.
#
#   run-all.sh BUILD_DIR_OR_PREFIX [LABEL]
#
# With LABEL, each transcript is also saved as results/NN-name.LABEL.txt
# (for example v263, or main-d478e6a6).
#
# Exit status: 0 if every reproducer gave a verdict (present or absent),
# 2 if any of them could not run.
set -u
[ $# -ge 1 ] && [ $# -le 2 ] || { echo "usage: $0 BUILD_DIR_OR_PREFIX [LABEL]"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
build=$1 label=${2:-}
summary= errors=0
for script in "$here"/[0-9][0-9]-*.sh; do
        name=$(basename "$script" .sh)
        echo "=== $name"
        transcript=$("$script" "$build" 2>&1)
        rc=$?
        printf '%s\n' "$transcript"
        if [ -n "$label" ]; then
                mkdir -p "$here/results"
                printf '%s\n' "$transcript" > "$here/results/$name.$label.txt"
        fi
        case $rc in
        0) verdict=present ;;
        1) verdict=absent ;;
        *) verdict=error; errors=$((errors + 1)) ;;
        esac
        summary+=$(printf '%-40s %s' "$name" "$verdict")$'\n'
        echo
done
echo "=== summary for $build"
printf '%s' "$summary"
[ "$errors" -eq 0 ] || exit 2
