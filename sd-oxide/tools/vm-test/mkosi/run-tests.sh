#!/bin/bash
# SPDX-License-Identifier: LGPL-2.1-or-later
# run-tests.sh TAG [TEST...]: runs upstream's integration tests, every test
# in a QEMU/KVM guest (TEST_PREFER_QEMU=1, as upstream's Arch CI job does).
# Without test names it runs the whole suite. Each test runs on "off" and
# then on "on" before the next one starts, one guest at a time, so a run
# that stops half way can still be compared.
#
# Results go to /work/results/TAG/VARIANT/: TEST.json (meson's test log),
# TEST.log and the journal of a failed test. A test that has a TEST.json is
# not run again: the same command continues a run that was cut off. Use
# another TAG to repeat a test.
#
# VARIANTS="off" or "on"  one variant only
# NOT_AFTER=EPOCH         start no test after this time (date +%s)
# TEST_SAVE_JOURNAL       as upstream; default: fail
# `touch /work/stop` ends the run after the current test; remove the file
# before the next run.
. "$(dirname "$0")/common.sh"
[ $# -ge 1 ] || { sed -n '3,/^\. /p' "$0" | sed '$d; s/^# \{0,1\}//' >&2; exit 2; }
tag=$1; shift
variants=${VARIANTS:-off on}
for v in $variants; do
    if [ "$(cat "$WORK/$v/built" 2>/dev/null)" != "$(cat "$WORK/commit")" ]; then
        echo "$v is not built from the commit in $WORK/commit; run build.sh $v" >&2
        exit 1
    fi
done
out=$WORK/results/$tag
mkdir -p "$out"
if [ -f "$out/commit" ] && [ "$(cat "$out/commit")" != "$(cat "$WORK/commit")" ]; then
    echo "$out holds results of another commit; use another TAG" >&2
    exit 1
fi
cp "$WORK/commit" "$out/commit"
if [ $# -eq 0 ]; then
    set -- $(jq -r '.[] | select(any(.suite[]; endswith("integration-tests"))) | .name' \
        "$WORK/${variants%% *}/systemd/build/meson-info/intro-tests.json")
fi
printf '%s\n' "$@" >> "$out/tests"

run_one() {
    local v=$1 t=$2 dir=$out/$1 rc
    local testlog=$WORK/$v/systemd/build/meson-logs/testlog-integration.json
    cd "$WORK/$v/systemd" || return
    use_runtime_dir "$v"
    mkdir -p "$dir/journal"
    : > "$testlog"      # so that an old result is never taken for this one
    $LOW mkosi box -- env TEST_PREFER_QEMU=1 TEST_SAVE_JOURNAL="${TEST_SAVE_JOURNAL:-fail}" \
        meson test -C build --no-rebuild --setup=integration --suite=integration-tests \
        --print-errorlogs --no-stdsplit --num-processes 1 "$t" > "$dir/$t.log" 2>&1 < /dev/null
    rc=$?
    mv build/test/journal/*.journal "$dir/journal/" 2>/dev/null
    if [ -s "$testlog" ]; then
        cp "$testlog" "$dir/$t.json"
        echo "$(date -u +%FT%TZ) $v $t $(jq -r '"\(.result) \(.duration | floor)s"' "$dir/$t.json")"
    else
        echo "$(date -u +%FT%TZ) $v $t NO RESULT, meson rc=$rc, see $dir/$t.log"
    fi
}

for t in "$@"; do
    for v in $variants; do
        [ -s "$out/$v/$t.json" ] && continue
        if [ -e "$WORK/stop" ] || { [ -n "${NOT_AFTER:-}" ] && [ "$(date +%s)" -ge "$NOT_AFTER" ]; }; then
            echo "TESTS-$tag-STOPPED before $v $t"
            exit 3
        fi
        run_one "$v" "$t"
    done
done 2>&1 | tee -a "$out/progress.log"
rc=${PIPESTATUS[0]}
[ "$rc" -eq 0 ] && echo "TESTS-$tag-DONE" | tee -a "$out/progress.log"
exit "$rc"
