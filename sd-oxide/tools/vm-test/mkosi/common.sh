# SPDX-License-Identifier: LGPL-2.1-or-later
# Sourced by the scripts that run in the pod. See README.md.
REPO=${REPO:-https://github.com/colsephiroth/sd-oxide}
MKOSI_COMMIT=0f3a363175a58ea4c41de59fbfda30458922e080   # MinimumVersion= of mkosi/mkosi.conf at v263
WORK=${WORK:-/work}
# The pod sees every CPU of the node; ninja, cargo and nproc count the ones
# the process may run on, so the affinity mask is the job limit.
CPUS=${CPUS:-0-9}
LOW="nice -n 19 ionice -c 3 taskset -c $CPUS"
export TMPDIR=$WORK/tmp
mkdir -p "$TMPDIR"

need_variant() {
    case ${1:-} in
        off|on) ;;
        *) echo "usage: $(basename "$0") $2" >&2; exit 2 ;;
    esac
}

# mkosi records running machines by name under the runtime directory. One
# directory per variant, or the same test in the other variant is refused
# with "Another virtual machine named ... is already running".
use_runtime_dir() {
    export XDG_RUNTIME_DIR=/run/sdo-$1
    mkdir -p "$XDG_RUNTIME_DIR"
}
