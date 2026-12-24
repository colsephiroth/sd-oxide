#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# The gate of CONTRIBUTING.md in one command: runs every check a pull
# request has to pass on the tree this script is in, prints one table with
# pass, FAIL or skip per step, and exits non-zero if any step failed.
#
#   tools/gate.sh [--quick] [--only STEPS] [--skip STEPS] [-j N] [--list]
#
# Steps, in order (STEPS is a comma-separated list of these names):
#
#   oracles      builds, where missing, the systemd 263 programs the tests
#                compare against, from this tree: systemd-escape,
#                systemd-analyze, systemctl, sd-oxide-extract-word-oracle
#                and sd-oxide-unit-oracle in $GATE_BUILD_DIR/oracle, and
#                libsystemd.so.0 and libsystemd-shared in $GATE_BUILD_DIR/off
#   verus        tools/verus.sh: 0 errors
#   clippy       cargo clippy --all-targets: no warnings
#   test         cargo test --release with every SD_ORACLE_* variable set:
#                all pass, every differential test ran, 0 differences
#   progress     tools/progress.py --check, and the links of README.md
#                and CONTRIBUTING.md and their twins in .github/
#                (tools/readme-status.py --links)
#   miri         tools/miri.sh
#   swap-build   builds the whole tree twice with -Dtests=true, in
#                $GATE_BUILD_DIR/on with -Dsd-oxide=true and in
#                $GATE_BUILD_DIR/off without
#   swap-tests   upstream's `meson test` in both, compared: upstream's
#                suite does not pass everywhere without root or a booted
#                systemd, so the check is that each test ends the same way
#                with the Rust as with the C. A test that differs is run
#                once more in both trees before it counts.
#   vm           the program $GATE_VM_TESTS names, for a VM test that
#                should count for the gate. Skipped unless it is set and
#                /dev/kvm is usable: the VM tests under tools/vm-test are
#                run by hand.
#
# --quick leaves out swap-build, swap-tests and vm. The default is all.
# A step left out by an option or by what the machine lacks (KVM) shows as
# "skip" and does not fail the gate; a missing tool or oracle does.
#
# Environment (all optional):
#   GATE_BUILD_DIR   where the builds and logs go (default: build-gate at
#                    the repository root, which git ignores). Nothing
#                    outside it and sd-oxide/target is written, and no
#                    other build directory is touched.
#   GATE_JOBS        parallel jobs for ninja, cargo and meson test
#                    (default: the number of CPUs); -j N sets it too
#   GATE_VM_TESTS    the program the vm step runs, without arguments
#                    (default: none, the step is skipped)
#   VERUS            the verus binary (tools/verus.sh; default: from PATH)
#   MIRI_TOOLCHAIN   as in tools/miri.sh
#   SD_ORACLE_ESCAPE, SD_ORACLE_EXTRACT, SD_ORACLE_ANALYZE,
#   SD_ORACLE_SYSTEMCTL, SD_ORACLE_UNIT, SD_ORACLE_LIBSYSTEMD
#                    name oracles that exist already; one that is set is
#                    used as it is and not built. Each program must say
#                    it is systemd 263: the distribution's is never used.
#   SD_CORPUS        as in the tests (default: sd-oxide/corpus)
#
# Logs of every step: $GATE_BUILD_DIR/logs/STEP.log.
set -u

here=$(cd "$(dirname "$0")" && pwd)
oxide=$(cd "$here/.." && pwd)
root=$(cd "$oxide/.." && pwd)

all_steps="oracles verus clippy test progress miri swap-build swap-tests vm"
quick_skips="swap-build swap-tests vm"
only=""
skips=""
jobs=${GATE_JOBS:-$(nproc)}

usage() { sed -n '3,/^set -u$/p' "$0" | sed '$d' | sed 's/^# \{0,1\}//'; }

while [ $# -gt 0 ]; do
    case $1 in
        --quick) skips="$skips $quick_skips" ;;
        --only) only="$only ${2:?--only needs a list of steps}"; shift ;;
        --only=*) only="$only ${1#--only=}" ;;
        --skip) skips="$skips ${2:?--skip needs a list of steps}"; shift ;;
        --skip=*) skips="$skips ${1#--skip=}" ;;
        -j) jobs=${2:?-j needs a number}; shift ;;
        -j*) jobs=${1#-j} ;;
        --list) printf '%s\n' $all_steps; exit 0 ;;
        -h|--help) usage; exit 0 ;;
        *) echo "gate.sh: unknown argument $1 (see --help)" >&2; exit 2 ;;
    esac
    shift
done
only=${only//,/ }
skips=${skips//,/ }
for s in $only $skips; do
    case " $all_steps " in
        *" $s "*) ;;
        *) echo "gate.sh: no step named $s (see --list)" >&2; exit 2 ;;
    esac
done
case $jobs in
    ''|*[!0-9]*|0) echo "gate.sh: the number of jobs must be a positive number, not '$jobs'" >&2; exit 2 ;;
esac

build=${GATE_BUILD_DIR:-$root/build-gate}
mkdir -p "$build/logs" || exit 2
build=$(cd "$build" && pwd)
logs=$build/logs
oracle_dir=$build/oracle
off_dir=$build/off
on_dir=$build/on

# The oracles: what the caller named stays, the rest is ours to build.
built_oracles=""
default_oracle() {
    # default_oracle VARIABLE PATH
    if [ -z "${!1:-}" ]; then
        printf -v "$1" '%s' "$2"
        built_oracles="$built_oracles $1"
    fi
    export "${1?}"
}
default_oracle SD_ORACLE_ESCAPE "$oracle_dir/systemd-escape"
default_oracle SD_ORACLE_ANALYZE "$oracle_dir/systemd-analyze"
default_oracle SD_ORACLE_SYSTEMCTL "$oracle_dir/systemctl"
default_oracle SD_ORACLE_EXTRACT "$oracle_dir/sd-oxide-extract-word-oracle"
default_oracle SD_ORACLE_UNIT "$oracle_dir/sd-oxide-unit-oracle"
default_oracle SD_ORACLE_LIBSYSTEMD "$off_dir"
ours() { case " $built_oracles " in *" $1 "*) return 0 ;; *) return 1 ;; esac; }

# A variable of the tests that turns the comparisons off has no place here.
unset SD_ORACLE_SKIP
export CARGO_BUILD_JOBS=$jobs

# detail: one line for the table, set by the step that is running.
detail=""
names=()
results=()
times=()
details=()
failed=0

wanted() {
    if [ -n "$only" ]; then
        case " $only " in *" $1 "*) ;; *) why="not in --only"; return 1 ;; esac
    fi
    case " $skips " in *" $1 "*) why="left out (--quick or --skip)"; return 1 ;; esac
    return 0
}

# A step function returns 0 for pass, 1 for fail and 77 for skip, with
# $detail saying why. Its output goes to the step's log.
step() {
    local name=$1 fn=$2 start=$SECONDS rc result
    detail=""
    if ! wanted "$name"; then
        names+=("$name"); results+=(skip); times+=(-); details+=("$why")
        return
    fi
    printf '== %s (log: %s)\n' "$name" "$logs/$name.log" >&2
    "$fn" >"$logs/$name.log" 2>&1
    rc=$?
    case $rc in
        0) result=pass ;;
        77) result=skip ;;
        *) result=FAIL; failed=1 ;;
    esac
    if [ $result = FAIL ]; then
        tail -n 25 "$logs/$name.log" | sed 's/^/   | /' >&2
    fi
    printf '== %s: %s%s\n' "$name" "$result" "${detail:+ ($detail)}" >&2
    names+=("$name"); results+=("$result"); times+=("$(elapsed $((SECONDS - start)))"); details+=("$detail")
}

elapsed() { printf '%dm%02ds' $(($1 / 60)) $(($1 % 60)); }

need() {
    # need PROGRAM...: fails the step when one is not there.
    local p
    for p in "$@"; do
        if ! command -v "$p" >/dev/null 2>&1; then
            detail="$p not found"
            echo "gate.sh: $p not found in PATH" >&2
            return 1
        fi
    done
}

# setup_tree DIR OPTION...: configures a build directory of ours once.
setup_tree() {
    local dir=$1
    shift
    [ -e "$dir/build.ninja" ] && return 0
    # ukify is a Python program that nothing swapped touches, and its build
    # step fails on a machine without python-pefile.
    meson setup "$dir" "$root" -Dman=disabled -Dhtml=disabled -Dukify=disabled "$@"
}

# The name of the versioned libsystemd.so target in a build directory.
libsystemd_target() {
    ninja -C "$1" -t targets all | sed -n 's/^\(libsystemd\.so\.[0-9.]*\): .*/\1/p' | head -n 1
}

# The name of the libsystemd-shared target in a build directory: the
# oracles that tests build for upstream's internal functions
# (tools/oracle/build-bus-oracle.sh) link it.
libsystemd_shared_target() {
    ninja -C "$1" -t targets all | sed -n 's/^\(src\/shared\/libsystemd-shared-[0-9.]*\.so\): .*/\1/p' | head -n 1
}

# has_shared DIR: the build directory has its libsystemd-shared.
has_shared() {
    local f
    for f in "$1"/src/shared/libsystemd-shared-*.so; do
        [ -e "$f" ] && return 0
    done
    return 1
}

# says_263 PROGRAM: the first line of --version names systemd 263.
says_263() {
    local v
    v=$("$1" --version 2>/dev/null | head -n 1)
    case $v in
        "systemd 263 "*) return 0 ;;
        *) echo "gate.sh: $1 is not systemd 263: '${v:-no output}'" >&2; return 1 ;;
    esac
}

step_oracles() {
    local missing="" v target shared
    need meson ninja cc python3 || return 1
    for v in SD_ORACLE_ESCAPE SD_ORACLE_ANALYZE SD_ORACLE_SYSTEMCTL SD_ORACLE_EXTRACT SD_ORACLE_UNIT; do
        if ours $v && ! [ -x "${!v}" ]; then missing="$missing $v"; fi
    done
    if [ -n "$missing" ]; then
        echo "gate.sh: building in $oracle_dir for:$missing"
        setup_tree "$oracle_dir" -Dmode=release -Dtests=false || { detail="meson setup failed"; return 1; }
        ninja -C "$oracle_dir" -j "$jobs" systemd-escape systemd-analyze systemctl ||
            { detail="ninja failed"; return 1; }
        if ours SD_ORACLE_EXTRACT; then
            "$here/oracle/build-extract-word-oracle.sh" "$oracle_dir" "$SD_ORACLE_EXTRACT" ||
                { detail="build-extract-word-oracle.sh failed"; return 1; }
        fi
        if ours SD_ORACLE_UNIT; then
            "$here/oracle/build-unit-oracle.sh" "$oracle_dir" "$SD_ORACLE_UNIT" ||
                { detail="build-unit-oracle.sh failed"; return 1; }
        fi
    fi
    if ours SD_ORACLE_LIBSYSTEMD && { ! [ -e "$off_dir/libsystemd.so.0" ] || ! has_shared "$off_dir" || ! [ -e "$off_dir/journalctl" ]; }; then
        echo "gate.sh: building libsystemd.so.0, libsystemd-shared and journalctl in $off_dir"
        setup_tree "$off_dir" -Dsd-oxide=false -Dtests=true || { detail="meson setup failed"; return 1; }
        target=$(libsystemd_target "$off_dir")
        [ -n "$target" ] || { detail="no libsystemd.so target in $off_dir"; return 1; }
        shared=$(libsystemd_shared_target "$off_dir")
        [ -n "$shared" ] || { detail="no libsystemd-shared target in $off_dir"; return 1; }
        ninja -C "$off_dir" -j "$jobs" "$target" "$shared" journalctl || { detail="ninja failed"; return 1; }
    fi
    check_oracles || return 1
    detail="$(echo "$built_oracles" | wc -w) of 6 from $build, $("$SD_ORACLE_ESCAPE" --version | head -n 1)"
}

# Every oracle is there and is 263. Also run before the tests, so that a
# missing one fails the gate instead of making a test fall back or skip.
check_oracles() {
    local v
    for v in SD_ORACLE_ESCAPE SD_ORACLE_ANALYZE SD_ORACLE_SYSTEMCTL SD_ORACLE_EXTRACT SD_ORACLE_UNIT; do
        if ! [ -x "${!v}" ]; then
            detail="$v: no program at ${!v}"
            echo "gate.sh: $detail" >&2
            return 1
        fi
    done
    if ! [ -e "$SD_ORACLE_LIBSYSTEMD/libsystemd.so.0" ]; then
        detail="SD_ORACLE_LIBSYSTEMD: no libsystemd.so.0 in $SD_ORACLE_LIBSYSTEMD"
        echo "gate.sh: $detail" >&2
        return 1
    fi
    if ! has_shared "$SD_ORACLE_LIBSYSTEMD"; then
        detail="SD_ORACLE_LIBSYSTEMD: no src/shared/libsystemd-shared-*.so in $SD_ORACLE_LIBSYSTEMD"
        echo "gate.sh: $detail" >&2
        return 1
    fi
    for v in SD_ORACLE_ESCAPE SD_ORACLE_ANALYZE SD_ORACLE_SYSTEMCTL; do
        says_263 "${!v}" || { detail="$v is not systemd 263"; return 1; }
    done
}

step_verus() {
    local rc sum
    if ! command -v "${VERUS:-verus}" >/dev/null 2>&1; then
        detail="${VERUS:-verus} not found; set VERUS"
        echo "gate.sh: $detail" >&2
        return 1
    fi
    "$here/verus.sh"
    rc=$?
    sum=$(grep '^verification results:: .* crates)$' "$logs/verus.log" | tail -n 1)
    detail=${sum#verification results:: }
    [ $rc -eq 0 ] || { detail="exit $rc${detail:+, $detail}"; return 1; }
    case $sum in
        *" verified, 0 errors "*) return 0 ;;
        *) detail=${detail:-no result line}; return 1 ;;
    esac
}

step_clippy() {
    local rc n
    need cargo cargo-clippy || return 1
    (cd "$oxide" && cargo clippy --all-targets)
    rc=$?
    n=$(grep -cE '^(warning|error)' "$logs/clippy.log")
    detail="$n warnings or errors"
    [ $rc -eq 0 ] && [ "$n" -eq 0 ]
}

step_test() {
    local rc sum
    need cargo cc || return 1
    check_oracles || return 1
    (cd "$oxide" && cargo test --release -- --nocapture)
    rc=$?
    # Per differential test: the comparisons it printed. One that printed
    # none did not compare anything, which is a failure here.
    sum=$(awk '
        /^ +Running / {
            cur = ""
            if (match($0, /tests\/[a-z0-9_]+_differential\.rs/)) {
                cur = substr($0, RSTART + 6, RLENGTH - 9)
                if (!(cur in seen)) { seen[cur] = 0; order[++n] = cur }
            }
        }
        /compared [0-9]+ cases, [0-9]+ differences$/ {
            lines++; cases += $(NF - 3); diffs += $(NF - 1)
            if (cur != "") seen[cur]++
        }
        /^test result: / { suites++; passed += $4; failed += $6 }
        END {
            for (i = 1; i <= n; i++) if (!seen[order[i]]) silent = silent " " order[i]
            printf "%d passed, %d failed in %d suites; %d differential tests, %d comparisons, %d cases, %d differences", passed, failed, suites, n, lines, cases, diffs
            if (silent != "") printf "; compared nothing:%s", silent
            printf "\n"
            exit !(failed == 0 && diffs == 0 && silent == "" && n > 0 && suites > 0)
        }' "$logs/test.log")
    local ok=$?
    detail=$sum
    [ $rc -eq 0 ] || { detail="exit $rc; $detail"; return 1; }
    return $ok
}

step_progress() {
    need python3 || return 1
    (cd "$oxide" && tools/progress.py --check && tools/readme-status.py --links)
}

step_miri() {
    local rc
    "$here/miri.sh"
    rc=$?
    detail=$(awk '/^test result: / { s++; p += $4; f += $6 } END { printf "%d passed, %d failed in %d suites", p, f, s }' "$logs/miri.log")
    [ $rc -eq 0 ] || { detail="exit $rc; $detail"; return 1; }
}

step_swap_build() {
    need meson ninja cc cargo python3 || return 1
    setup_tree "$off_dir" -Dsd-oxide=false -Dtests=true || { detail="meson setup (off) failed"; return 1; }
    setup_tree "$on_dir" -Dsd-oxide=true -Dtests=true || { detail="meson setup (on) failed"; return 1; }
    ninja -C "$off_dir" -j "$jobs" || { detail="ninja (off) failed"; return 1; }
    ninja -C "$on_dir" -j "$jobs" || { detail="ninja (on) failed"; return 1; }
    detail="-Dsd-oxide=true in $on_dir, off in $off_dir"
}

# meson test with a small, fixed environment: the same for both trees, and
# meson writes the environment of every test into testlog.json, which is no
# place for whatever tokens the caller's shell holds.
meson_test() {
    local dir=$1
    shift
    env -i PATH="$PATH" HOME="$HOME" LANG=C.UTF-8 TERM="${TERM:-dumb}" ${TMPDIR:+"TMPDIR=$TMPDIR"} \
        meson test -C "$dir" --no-rebuild --num-processes "$jobs" \
        --timeout-multiplier "${GATE_TEST_TIMEOUT_MULTIPLIER:-3}" "$@"
}

# compare_tests MODE: reads testlog.json (and retry.json, if there, which
# overrides it per test) of both trees. MODE "names" prints the tests whose
# results differ, one per line, as meson test takes them; "summary" prints
# the line for the table and fails when any differ.
compare_tests() {
    python3 - "$on_dir" "$off_dir" "$1" <<'PY'
import json, os, sys

def results(build):
    out = {}
    for log in ("testlog.json", "retry.json"):
        path = os.path.join(build, "meson-logs", log)
        if not os.path.exists(path):
            continue
        with open(path, encoding="utf-8") as f:
            for line in f:
                t = json.loads(line)
                out[t["name"]] = t["result"]
    return out

def option(build):
    with open(os.path.join(build, "meson-info", "intro-buildoptions.json"), encoding="utf-8") as f:
        return [o["value"] for o in json.load(f) if o["name"] == "sd-oxide"][0]

on_dir, off_dir, mode = sys.argv[1:]
if option(on_dir) is not True or option(off_dir) is not False:
    sys.exit("the build directories are not configured with -Dsd-oxide=true and false")
on, off = results(on_dir), results(off_dir)
different = sorted(n for n in set(on) | set(off) if on.get(n) != off.get(n))
if mode == "names":
    # "test - systemd:test-foo" -> "systemd:test-foo"
    for n in different:
        print(n.split(" - ", 1)[-1])
    sys.exit(0)

def tally(r):
    ok = sum(1 for v in r.values() if v in ("OK", "EXPECTEDFAIL"))
    skip = sum(1 for v in r.values() if v == "SKIP")
    return "%d tests, %d passed, %d failed, %d skipped" % (len(r), ok, len(r) - ok - skip, skip)

print("on: %s; off: %s; %d different" % (tally(on), tally(off), len(different)))
for n in different:
    print("different: %s: on %s, off %s" % (n, on.get(n, "not run"), off.get(n, "not run")), file=sys.stderr)
sys.exit(0 if on and off and not different else 1)
PY
}

step_swap_tests() {
    local d names again
    need meson python3 || return 1
    for d in "$off_dir" "$on_dir"; do
        if ! [ -e "$d/build.ninja" ]; then
            detail="$d is not built (run the swap-build step)"
            return 1
        fi
        rm -f "$d/meson-logs/testlog.json" "$d/meson-logs/retry.json"
        # Its exit status says whether every test passed, which is not the
        # question; the logs are.
        meson_test "$d" || true
        if ! [ -s "$d/meson-logs/testlog.json" ]; then
            detail="meson test left no testlog.json in $d"
            return 1
        fi
    done
    names=$(compare_tests names) || { detail="cannot compare the test logs"; return 1; }
    if [ -n "$names" ]; then
        echo "gate.sh: differing after the first run, run again in both trees:"
        echo "$names"
        mapfile -t again <<<"$names"
        for d in "$off_dir" "$on_dir"; do
            meson_test "$d" --logbase retry "${again[@]}" || true
        done
    fi
    detail=$(compare_tests summary)
}

kvm_usable() { [ -c /dev/kvm ] && [ -r /dev/kvm ] && [ -w /dev/kvm ]; }

step_vm() {
    local tests=${GATE_VM_TESTS:-}
    if [ -z "$tests" ]; then
        detail="the VM tests are run by hand (GATE_VM_TESTS names a program to run here)"
        return 77
    fi
    if ! kvm_usable; then
        detail="no usable /dev/kvm here (in a container: --device /dev/kvm)"
        return 77
    fi
    if ! [ -x "$tests" ]; then
        detail="GATE_VM_TESTS: no program at $tests"
        echo "gate.sh: $detail" >&2
        return 1
    fi
    GATE_BUILD_DIR=$build GATE_JOBS=$jobs "$tests" || { detail="$tests failed"; return 1; }
    detail=$tests
}

echo "gate.sh: $(git -C "$root" rev-parse --short=10 HEAD 2>/dev/null || echo "no git") in $root, $jobs jobs, builds in $build" >&2
start=$SECONDS
step oracles step_oracles
step verus step_verus
step clippy step_clippy
step test step_test
step progress step_progress
step miri step_miri
step swap-build step_swap_build
step swap-tests step_swap_tests
step vm step_vm

{
    echo
    printf '%-11s %-6s %8s  %s\n' STEP RESULT TIME DETAIL
    for i in "${!names[@]}"; do
        printf '%-11s %-6s %8s  %s\n' "${names[$i]}" "${results[$i]}" "${times[$i]}" "${details[$i]}"
    done
    printf '%-11s %-6s %8s\n' total "$([ $failed -eq 0 ] && echo pass || echo FAIL)" "$(elapsed $((SECONDS - start)))"
} | tee "$logs/summary.txt"
exit $failed
