#!/bin/bash
# SPDX-License-Identifier: LGPL-2.1-or-later
# run-tests.sh off|on TAG [TEST...]: runs upstream's integration tests on
# one variant, every test in a QEMU/KVM guest (TEST_PREFER_QEMU=1, as
# upstream's Arch CI job does), and keeps meson's logs under
# /work/results/VARIANT-TAG/. Without test names it runs the whole suite.
. "$(dirname "$0")/common.sh"
v=$1; tag=$2; shift 2
cd $WORK/$v/systemd
out=$WORK/results/$v-$tag
mkdir -p $out
# mkosi keeps the names of running machines under the runtime directory:
# one per variant, so that both can run the same test at the same time.
export XDG_RUNTIME_DIR=/run/sdo-$v
mkdir -p $XDG_RUNTIME_DIR
$LOW mkosi box -- env TEST_PREFER_QEMU=1 TEST_SAVE_JOURNAL=${TEST_SAVE_JOURNAL:-fail} \
    meson test -C build --no-rebuild --setup=integration --suite=integration-tests \
    --print-errorlogs --no-stdsplit --num-processes ${NPROC:-1} ${MESON_TEST_ARGS:-} "$@" > $out/meson-test.log 2>&1
echo "meson test rc=$?" >> $out/meson-test.log
cp build/meson-logs/testlog-integration.json build/meson-logs/testlog-integration.txt $out/ 2>/dev/null
mkdir -p $out/journal; mv build/test/journal/*.journal $out/journal/ 2>/dev/null
echo TESTS-$v-$tag-DONE >> $out/meson-test.log
