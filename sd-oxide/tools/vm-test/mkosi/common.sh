# SPDX-License-Identifier: LGPL-2.1-or-later
# Sourced by the scripts that run in the pod.
BRANCH=${BRANCH:-claude/unit-file-syntax-layer}
REPO=${REPO:-https://github.com/colsephiroth/systemd}
MKOSI_COMMIT=0f3a363175a58ea4c41de59fbfda30458922e080   # MinimumVersion= of mkosi/mkosi.conf at v263
WORK=/work
# The pod sees all 32 CPUs of the node; ninja, cargo and nproc count the
# ones the process may run on, so the affinity mask is the job limit.
CPUS=${CPUS:-0-9}
LOW="nice -n 19 ionice -c 3 taskset -c $CPUS"
export TMPDIR=$WORK/tmp
mkdir -p "$TMPDIR"
