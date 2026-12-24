#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# Run the differential tests, then the lexer and the unit name comparison over
# each corpus, and append one JSON line per measurement to
# stats/history.jsonl, so results can be compared from one iteration to the
# next.
#
#   tools/stats.sh            run and append
#   tools/stats.sh --counts   only the counts of tools/progress.py: what is
#                             ported, and the symbols of libsystemd.so.0.
#                             Takes seconds and needs only python3; the
#                             figures of the tests and of Verus stay those of
#                             the last full run
#   tools/stats.sh --to FILE  run and write the rows to FILE, leaving the
#                             history and README.md as they are
#   tools/stats.sh --add FILE append the rows of such a FILE, unless they are
#                             there already, and refresh README.md; runs
#                             nothing. docs/progress.md ("Keeping the numbers
#                             current") says where the files come from
#   tools/stats.sh --from-gate
#                             the same with the totals of the tests and of
#                             Verus from the newest finished run of the gate
#                             workflow on sd-oxide. Needs gh
#   tools/stats.sh --show     print the history as a table
#
# After tools/gate.sh nothing needs to be set: an oracle that is not named
# below is taken from the gate's build directory if it is there.
#
# When a test fails, or gives no result though its oracle is there, the
# script goes on with the rest, names every one of them at its end, leaves
# README.md as it is and exits with 1. The rows of such a run are not to be
# committed.
#
# Rows measured on the code that origin/sd-oxide holds get "merged":true.
# The figures and the graph in README.md use only those.
#
# Environment:
#   GATE_BUILD_DIR    as in tools/gate.sh (default: build-gate at the
#                     repository root)
#   SD_STATS_COMMIT   the commit to record (default: HEAD)
#   SD_ORACLE_ESCAPE  systemd-escape to compare against (default: from $PATH);
#                     the one oracle that has to be there, and be 263
#   SD_ORACLE_CASES   cases per escape mode (default 5000)
#   SD_ORACLE_EXTRACT extract_first_word() oracle from
#                     tools/oracle/build-extract-word-oracle.sh; the word
#                     splitting row is skipped if unset
#   SD_ORACLE_CGROUP  cgroup-util.c oracle from
#                     tools/oracle/build-cgroup-oracle.sh; built from
#                     SD_ORACLE_LIBSYSTEMD if unset, and the cgroup path row
#                     is skipped without either
#   SD_ORACLE_TIME    time span, timestamp and local time oracle from
#                     tools/oracle/build-time-oracle.sh; built from
#                     SD_ORACLE_LIBSYSTEMD if unset, and its rows are
#                     skipped without either
#   SD_CORPUS         unit file corpus (the directory holding
#                     provenance.jsonl and blobs/); default: corpus/
#   SD_STATS_LOG      file to append the full output of every test run to
#   SD_ORACLE_ANALYZE, SD_ORACLE_SYSTEMCTL
#                     systemd-analyze and systemctl for the unit file
#                     resolution row, skipped if the first is unset
#   SD_ORACLE_UNIT    manager oracle from tools/oracle/build-unit-oracle.sh;
#                     the specifier and drop-in rows are skipped if unset
#                     (the settings rows need it, SD_ORACLE_ANALYZE and
#                     SD_ORACLE_SYSTEMCTL)
#   VERUS             the verus binary; without it the "verified" row says
#                     that the proofs were not checked
#   SD_ORACLE_LIBSYSTEMD
#                     directory with v263's libsystemd.so.0, built without
#                     -Dsd-oxide=true; the rows of the Rust library
#                     (differential, ABI, programs) are skipped if unset
#   SD_SWAP_BUILD_ON, SD_SWAP_BUILD_OFF
#                     build directories of this tree configured with and
#                     without -Dsd-oxide=true, in which `meson test` has run
#                     (the swap-tests row is skipped unless both are set)
#   SD_REF            checkout of upstream systemd, for its unit corpora
#                     (default: the repository root, which is upstream at v263)
set -u
called_from=$PWD
cd "$(dirname "$0")/.." || exit 1
history=stats/history.jsonl

if [ "${1:-}" = "--show" ]; then
    # Flatten each record to "key=value" columns; needs nothing but sed.
    sed -e 's/^{//' -e 's/}$//' -e 's/"\([a-z_]*\)":/\1=/g' -e 's/,\([a-z_]*=\)/  \1/g' "$history"
    exit 0
fi

to=""
counts_only=""
file=${2:-}
case $file in ""|/*) ;; *) file=$called_from/$file ;; esac
if [ "${1:-}" = --from-gate ]; then
    # A notice of the run, which GitHub's API serves as an annotation of its
    # job; the full rows are in the run's artifact.
    repo=repos/${SD_STATS_REPO:-colsephiroth/sd-oxide}
    run=$(gh api "$repo/actions/workflows/sd-oxide-gate.yml/runs?branch=sd-oxide&event=push&status=success&per_page=1" \
        --jq '.workflow_runs[0].id // empty') || exit 1
    [ -n "$run" ] || { echo "stats.sh: no finished run on sd-oxide" >&2; exit 1; }
    job=$(gh api "$repo/actions/runs/$run/jobs" --jq '.jobs[0].id') || exit 1
    file=$(mktemp)
    trap 'rm -f "$file"' EXIT
    gh api "$repo/check-runs/$job/annotations" \
        --jq '.[] | select(.title == "sd-oxide totals") | .message' >"$file" || exit 1
    [ -s "$file" ] || { echo "stats.sh: run $run has no totals" >&2; exit 1; }
    tools/stats.sh --add "$file"
    exit
fi
case "${1:-}" in
    "") ;;
    --counts) counts_only=1 ;;
    --to)
        to=${file:?--to needs a file}
        : >"$to" || exit 1
        history=$to
        ;;
    --add)
        python3 - "${file:?--add needs a file}" "$history" <<'PY' || exit 1
import json, sys

with open(sys.argv[1], encoding="utf-8") as f:
    new = [line.strip() for line in f if line.strip()]
for line in new:
    row = json.loads(line)
    if not all(isinstance(row.get(k), str) for k in ("time", "commit", "kind", "corpus", "oracle")):
        sys.exit("not a row of the history: " + line)
with open(sys.argv[2], "r+", encoding="utf-8") as f:
    there = set(f.read().splitlines())
    new = [line for line in new if line not in there]
    f.writelines(line + "\n" for line in new)
print("%d rows added" % len(new))
PY
        exec tools/readme-status.py --write
        ;;
    *) echo "stats.sh: unknown argument $1" >&2; exit 2 ;;
esac

# What the caller did not name comes from the gate's builds, if they are there.
gate=${GATE_BUILD_DIR:-$PWD/../build-gate}
gate_default() { # variable path-that-must-exist [value]
    if [ -z "${!1:-}" ] && [ -e "$2" ]; then export "$1=${3:-$2}"; fi
}
gate_default SD_ORACLE_ESCAPE "$gate/oracle/systemd-escape"
gate_default SD_ORACLE_ANALYZE "$gate/oracle/systemd-analyze"
gate_default SD_ORACLE_SYSTEMCTL "$gate/oracle/systemctl"
gate_default SD_ORACLE_EXTRACT "$gate/oracle/sd-oxide-extract-word-oracle"
gate_default SD_ORACLE_UNIT "$gate/oracle/sd-oxide-unit-oracle"
gate_default SD_ORACLE_LIBSYSTEMD "$gate/off/libsystemd.so.0" "$gate/off"
if [ -e "$gate/on/meson-logs/testlog.json" ] && [ -e "$gate/off/meson-logs/testlog.json" ]; then
    gate_default SD_SWAP_BUILD_ON "$gate/on"
    gate_default SD_SWAP_BUILD_OFF "$gate/off"
fi
if command -v verus >/dev/null 2>&1; then export VERUS="${VERUS:-verus}"; fi

export SD_ORACLE_ESCAPE="${SD_ORACLE_ESCAPE:-systemd-escape}"
export SD_ORACLE_CASES="${SD_ORACLE_CASES:-5000}"
ref="${SD_REF:-..}"
corpus="${SD_CORPUS:-corpus}"
# The differential tests find the same default themselves; the rows below
# need the name.
if [ -z "${SD_CORPUS:-}" ] && [ -f corpus/provenance.jsonl ]; then
    SD_CORPUS=$PWD/corpus
    export SD_CORPUS
fi
log="${SD_STATS_LOG:-/dev/null}"

commit=$(git rev-parse --short=12 HEAD 2>/dev/null || echo unknown)
[ -n "${SD_STATS_COMMIT:-}" ] && commit=${SD_STATS_COMMIT:0:12}
# Is what gets measured the same as in sd-oxide? A branch that only changes
# documentation or tools measures the merged code too.
merged=""
if git rev-parse -q --verify origin/sd-oxide >/dev/null 2>&1 &&
    git diff --quiet origin/sd-oxide -- Cargo.toml Cargo.lock crates corpus docs/properties \
        port-map.tsv port-map-libsystemd.tsv ../src ../test ../units ../meson.build 2>/dev/null; then
    merged=',"merged":true'
fi
[ -n "$(git status --porcelain 2>/dev/null)" ] && commit="$commit-dirty"
now=$(date -u +%Y-%m-%dT%H:%M:%SZ)
host_os=$(. /etc/os-release 2>/dev/null; echo "${ID:-unknown}-${VERSION_ID:-rolling}")

record() { # kind corpus oracle rest-of-json
    printf '{"time":"%s","commit":"%s","kind":"%s","corpus":"%s","oracle":"%s",%s%s}\n' \
        "$now" "$commit" "$1" "$2" "$3" "$4" "$merged" | tee -a "$history"
}

record_progress() { # the lines of tools/progress.py --json on stdin
    local kind rest
    while read -r kind rest; do
        case "$kind" in
            converted) record converted "upstream $tag basic core fundamental shared libsystemd-for-pid1" "port annotations" "$rest" ;;
            verified) record verified "sd-oxide crates" "verus" "$rest" ;;
            # The libsystemd track: the public library libsystemd.so.0, its
            # Rust, and its exported symbols API by API.
            converted-libsystemd) record converted "upstream $tag public libsystemd.so.0" "port annotations" "$rest" ;;
            verified-libsystemd) record verified "sd-oxide libsystemd crates" "verus" "$rest" ;;
            api-libsystemd) record exported-api "upstream $tag libsystemd.sym" "port annotations" "$rest" ;;
        esac
    done
}

tag=$(cat "$ref/meson.version" 2>/dev/null || echo unknown); tag="v$tag"

if [ -n "$counts_only" ]; then
    tools/progress.py --check || exit 1
    # Not the "verified" rows: they hold only if the proofs were checked.
    tools/progress.py --json | grep -v '^verified' | record_progress
    exec tools/readme-status.py --write
fi

# What failed, one line each. A file, since some tests run in a subshell.
failures=$(mktemp) || exit 1
tree=""
trap 'rm -rf "$failures" ${tree:+"$tree"}' EXIT

failed() { # what; the output that says why is in $out
    printf '%s\n' "$1" >>"$failures"
    echo "stats.sh: $1" >&2
    { printf '%s\n' "$out" | grep -A 3 'panicked at' | head -n 40
      printf '%s\n' "$out" | tail -n 12; } | sed 's/^/   | /' >&2
}

run_test() { # argument of cargo test...: runs it and leaves its output in $out.
    # $label, if set, tells apart what runs more than once.
    local label=${label:-}
    test_failed=""
    out=$(cargo test --release --quiet "$@" -- --nocapture 2>&1) || test_failed=1
    printf '%s\n' "$out" >>"$log"
    # The dot of a test that ended can stand before the next one's line.
    out=$(printf '%s\n' "$out" | sed 's/^\.*//')
    [ -z "$test_failed" ] || failed "cargo test $* failed${label:+ ($label)}"
}

no_result() { # what; after what sets $test_failed
    # One that failed is named already.
    [ -n "$test_failed" ] || failed "$1 produced no result"
}

cargo build --release --quiet || exit 1

# 1. Unit name escaping against systemd-escape.
run_test --test escape_differential
oracle=$(printf '%s\n' "$out" | sed -n 's/^oracle: .*: \(systemd [0-9][^ ]*\).*/\1/p' | head -1)
counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
if [ -n "$counts" ]; then
    record escape-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown}" "$counts"
else
    no_result "escape differential test"
fi

# 2. Unit name parsing against systemd-escape, on generated names.
run_test --test name_differential matches_systemd_escape_on_generated_names
counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
accepted=$(printf '%s\n' "$out" | sed -n 's/^upstream accepted \([0-9]*\) of .*/"accepted":\1/p' | head -1)
if [ -n "$counts" ]; then
    record name-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown}" "$counts${accepted:+,$accepted}"
else
    no_result "name differential test"
fi

# 3. Word splitting against upstream's extract_first_word(), through the
#    oracle built by tools/oracle/build-extract-word-oracle.sh.
if [ -n "${SD_ORACLE_EXTRACT:-}" ]; then
    run_test --test words_differential
    counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
    given=$(printf '%s\n' "$out" | sed -n 's/^upstream gave \([0-9]*\) words and \([0-9]*\) errors$/"words":\1,"errors":\2/p' | head -1)
    if [ -n "$counts" ]; then
        record words-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown} libbasic" "$counts${given:+,$given}"
    else
        no_result "words differential test"
    fi
fi

# 3a. Cgroup path helpers against upstream's cgroup-util.c, through the
#     oracle built by tools/oracle/build-cgroup-oracle.sh.
if [ -n "${SD_ORACLE_CGROUP:-}${SD_ORACLE_LIBSYSTEMD:-}" ]; then
    run_test --test cgroup_differential
    counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
    if [ -n "$counts" ]; then
        record cgroup-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown} libbasic" "$counts"
    else
        no_result "cgroup differential test"
    fi
fi

# 3f. Conditions and asserts against systemd-analyze condition.
if [ -n "${SD_ORACLE_ANALYZE:-}" ]; then
    run_test --test condition_differential
    counts=$(printf '%s\n' "$out" | awk '/^compared [0-9]* cases, [0-9]* differences$/ { c += $2; d += $4; n++ } END { if (n) printf "\"cases\":%d,\"differences\":%d", c, d }')
    if [ -n "$counts" ]; then
        record condition-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown} analyze" "$counts"
    else
        no_result "condition differential test"
    fi
fi

# 3b. Unit file resolution against systemd-analyze and systemctl.
if [ -n "${SD_ORACLE_ANALYZE:-}" ]; then
    run_test --test resolve_differential
    counts=$(printf '%s\n' "$out" | awk '/^compared [0-9]* cases, [0-9]* differences$/ { c += $2; d += $4; n++ } END { if (n) printf "\"cases\":%d,\"differences\":%d", c, d }')
    if [ -n "$counts" ]; then
        record resolve-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown} analyze${SD_ORACLE_SYSTEMCTL:+ systemctl}" "$counts"
    else
        no_result "resolve differential test"
    fi
fi

# 3b2. Calendar expressions against systemd-analyze calendar, under
#      several values of TZ: error, normalized form and the next five
#      elapses.
if [ -n "${SD_ORACLE_ANALYZE:-}" ]; then
    run_test --test calendar_differential
    counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
    given=$(printf '%s\n' "$out" | sed -n 's/^[0-9]* expressions: \([0-9]*\) rejected, \([0-9]*\) with elapses, \([0-9]*\) that never elapse, \([0-9]*\) in a state of the time zone code.*/"rejected":\1,"elapsing":\2,"never":\3,"unsupported":\4/p' | head -1)
    if [ -n "$counts" ]; then
        record calendar-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown} analyze" "$counts${given:+,$given}"
    else
        no_result "calendar differential test"
    fi
fi

# 3b3. Time spans and timestamps against upstream's functions, under
#      several values of TZ.
if [ -n "${SD_ORACLE_TIME:-}${SD_ORACLE_LIBSYSTEMD:-}" ]; then
    run_test --test time_differential
    counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
    given=$(printf '%s\n' "$out" | sed -n 's/^\([0-9]*\) time spans printed, \([0-9]*\) parsed, \([0-9]*\) timestamps printed, \([0-9]*\) relative, \([0-9]*\) parsed: \([0-9]*\) accepted, [0-9]* that depend on the clock; \([0-9]*\) cases in a state of the time zone code.*/"timestamps_parsed":\5,"accepted":\6,"unsupported":\7/p' | head -1)
    if [ -n "$counts" ]; then
        record time-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown} libbasic" "$counts${given:+,$given}"
    else
        no_result "time differential test"
    fi
fi

# 3b4. Local time against glibc: localtime_r(), gmtime_r(), mktime() and
#      timegm() in sequences of calls, one oracle process per sequence.
if [ -n "${SD_ORACLE_TIME:-}${SD_ORACLE_LIBSYSTEMD:-}" ]; then
    run_test --test tz_differential
    counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
    given=$(printf '%s\n' "$out" | sed -n 's/^local time: \([0-9]*\) sessions, \([0-9]*\) of them cut short.*/"sessions":\1,"cut_short":\2/p' | head -1)
    if [ -n "$counts" ]; then
        record tz-diff "generated seed=${SD_ORACLE_SEED:-default}" "glibc $(getconf GNU_LIBC_VERSION 2>/dev/null | cut -d' ' -f2)" "$counts${given:+,$given}"
    else
        no_result "local time differential test"
    fi
fi

# 3c. Specifier expansion against a v263 manager in test mode, on generated
#     strings and on every value with a % in the collected distro corpus.
if [ -n "${SD_ORACLE_UNIT:-}" ]; then
    for t in generated_strings corpus_values; do
        run_test --test specifier_differential "matches_upstream_on_$t"
        counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
        given=$(printf '%s\n' "$out" | sed -n 's/^upstream expanded \([0-9]*\) strings and refused \([0-9]*\)$/"expanded":\1,"refused":\2/p' | head -1)
        if [ "$t" = generated_strings ]; then
            what="generated seed=${SD_ORACLE_SEED:-default}"
        else
            [ -n "${SD_CORPUS:-}" ] || continue
            what=$(cat "$SD_CORPUS/ID" 2>/dev/null || basename "$SD_CORPUS")
        fi
        if [ -n "$counts" ]; then
            record specifier-diff "$what" "${oracle:-unknown} libsystemd-core" "$counts${given:+,$given}"
        else
            no_result "specifier differential test for $t"
        fi
    done
fi

# 3c2. Drop-ins against a v263 manager's functions: the path and the escapes
#      on generated strings, and what writing one leaves behind, under
#      several umasks. Two tests, so two lines.
if [ -n "${SD_ORACLE_UNIT:-}" ]; then
    run_test --test dropin_differential
    counts=$(printf '%s\n' "$out" | awk '/^compared [0-9]* cases, [0-9]* differences$/ { c += $2; d += $4; n++ } END { if (n == 2) printf "\"cases\":%d,\"differences\":%d", c, d }')
    if [ -n "$counts" ]; then
        record dropin-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown} libsystemd-core" "$counts"
    else
        no_result "drop-in differential test"
    fi
fi

# 3d. Typed settings against a v263 manager in test mode, read with 263's
#     systemctl show and systemd-analyze verify: generated units, and every
#     unit of the collected distro corpus under both managers.
if [ -n "${SD_ORACLE_UNIT:-}" ] && [ -n "${SD_ORACLE_ANALYZE:-}" ] && [ -n "${SD_ORACLE_SYSTEMCTL:-}" ]; then
    for t in generated_units corpus_units; do
        if [ "$t" = generated_units ]; then
            what="generated seed=${SD_ORACLE_SEED:-default}"
        else
            [ -n "${SD_CORPUS:-}" ] || continue
            what=$(cat "$SD_CORPUS/ID" 2>/dev/null || basename "$SD_CORPUS")
        fi
        run_test --test settings_differential "matches_upstream_on_$t"
        counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
        given=$(printf '%s\n' "$out" | sed -n 's/^[a-z]*: [0-9]* units, \([0-9]*\) properties, \([0-9]*\) dependencies, \([0-9]*\) conditions, \([0-9]*\) complaints.*$/"properties":\1,"dependencies":\2,"conditions":\3,"complaints":\4/p' | head -1)
        if [ -n "$counts" ]; then
            record settings-diff "$what" "${oracle:-unknown} libsystemd-core systemctl analyze" "$counts${given:+,$given}"
        else
            no_result "settings differential test for $t"
        fi
    done
fi

# 3e. The state of unit files against 263's systemctl --root=DIR is-enabled,
#     on generated trees, and what mask, unmask, link, disable, enable,
#     reenable, add-wants, add-requires, set-default and revert do to such
#     trees.
if [ -n "${SD_ORACLE_SYSTEMCTL:-}" ]; then
    run_test --test install_differential matches_upstream_on_generated_trees
    counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
    if [ -n "$counts" ]; then
        record install-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown} systemctl" "$counts"
    else
        no_result "install differential test"
    fi
    run_test --test install_differential matches_upstream_on_changes
    counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
    if [ -n "$counts" ]; then
        record install-change-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown} systemctl" "$counts"
    else
        no_result "install change differential test"
    fi
fi

# 4. Lexer and unit names over each corpus. There is no automated upstream comparison for
#    the lexer yet, so the oracle is "none" and only our own counts are kept.
unit_files() { # dir...
    local types='service\|socket\|target\|mount\|automount\|swap\|timer\|path\|slice\|scope'
    # Unit files, plus drop-ins that sit in a unit's own .d directory.
    find "$@" \( -type f -o -type l \) \
        \( -regex ".*\.\($types\)" -o -regex ".*\.\($types\)\.d/[^/]*\.conf" \) -print0 2>/dev/null
}
lex_corpus() { # name, file list on stdin (NUL separated)
    local name=$1 summary
    summary=$(xargs -0 -r ./target/release/sd-unit lex 2>/dev/null | awk '
        { f+=$1; e+=$3; w+=$5; r+=$7; u+=$9 }
        END { if (NR) printf "\"files\":%d,\"entries\":%d,\"warnings\":%d,\"rejected\":%d,\"unreadable\":%d", f, e, w, r, u }')
    [ -n "$summary" ] && record lex "$name" none "$summary"
}
# Unit names in a corpus: each unit file's name, and the unit a drop-in
# directory belongs to. Mangled and split by systemd-escape and by us.
names_corpus() { # name, file list on stdin (NUL separated)
    local name=$1 list out counts kinds
    list=$(mktemp)
    xargs -0 -r -n1 printf '%s\n' | sed -e 's|\.d/[^/]*\.conf$||' -e 's|.*/||' | sort -u >"$list"
    if [ -s "$list" ]; then
        label="$name" SD_ORACLE_NAMES="$list" run_test --test name_differential matches_systemd_escape_on_names
        counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
        kinds=$(printf '%s\n' "$out" | sed -n 's/^names: \([0-9]*\) plain, \([0-9]*\) template, \([0-9]*\) instance, \([0-9]*\) invalid$/"plain":\1,"template":\2,"instance":\3,"invalid":\4/p' | head -1)
        if [ -n "$counts" ]; then
            record name-corpus-diff "$name" "${oracle:-unknown}" "$counts${kinds:+,$kinds}"
        else
            no_result "name corpus test for $name"
        fi
    fi
    rm -f "$list"
}
each_corpus() { # name, file list on stdin: run every per-corpus measurement
    local files
    files=$(mktemp)
    cat >"$files"
    lex_corpus "$1" <"$files"
    names_corpus "$1" <"$files"
    rm -f "$files"
}

[ -d /usr/lib/systemd/system ] && unit_files /usr/lib/systemd/system | each_corpus "distro-units $host_os"
if [ -d "$ref" ]; then
    unit_files "$ref/units" "$ref/test" | each_corpus "upstream-units-and-tests $tag"
    find "$ref/test/fuzz/fuzz-unit-file" -type f -print0 | lex_corpus "upstream-fuzz-unit-file $tag"
fi

# 5. Lexer and unit names over the collected distro corpus, one row per source and release.
#    The corpus stores contents by hash, so lay each source out as a tree of
#    symlinks first: the lexer takes the unit type from the file name.
if [ -f "$corpus/provenance.jsonl" ]; then
    tree=$(mktemp -d)
    corpus_id=$(basename "$(cd "$corpus" && pwd -P)")
    [ -f "$corpus/ID" ] && corpus_id=$(cat "$corpus/ID")
    python3 - "$corpus" "$tree" <<'PY' || out="" failed "the corpus cannot be laid out"
import json, os, sys
corpus, tree = os.path.abspath(sys.argv[1]), sys.argv[2]
for line in open(os.path.join(corpus, "provenance.jsonl")):
    row = json.loads(line)
    if row.get("type") != "file":
        continue  # symlink rows are aliases and .wants links, not content
    rel = os.path.normpath("/" + row["path"]).lstrip("/")
    dest = os.path.join(tree, "%s-%s" % (row["source"], row["release"]), row["package"], rel)
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    if not os.path.lexists(dest):
        os.symlink(os.path.join(corpus, "blobs", row["sha256"]), dest)
PY
    for dir in "$tree"/*/; do
        unit_files "$dir" | each_corpus "$corpus_id $(basename "$dir")"
    done
fi

# 5b. The swap: upstream's own test suite on a build that takes the
#     functions of crates/sd-oxide-ffi from Rust (-Dsd-oxide=true), next to
#     the same suite on a build that does not. Measured elsewhere, read
#     here: both variables name build directories in which `meson test` has
#     run, and the row is what their meson-logs/testlog.json say.
if [ -n "${SD_SWAP_BUILD_ON:-}" ] && [ -n "${SD_SWAP_BUILD_OFF:-}" ]; then
    counts=$(python3 - "$SD_SWAP_BUILD_ON" "$SD_SWAP_BUILD_OFF" <<'PY'
import json, sys

def results(build):
    out = {}
    with open(build + "/meson-logs/testlog.json", encoding="utf-8") as f:
        for line in f:
            t = json.loads(line)
            out[t["name"]] = t["result"]
    return out

def option(build):
    with open(build + "/meson-info/intro-buildoptions.json", encoding="utf-8") as f:
        return [o["value"] for o in json.load(f) if o["name"] == "sd-oxide"][0]

on, off = results(sys.argv[1]), results(sys.argv[2])
if option(sys.argv[1]) is not True or option(sys.argv[2]) is not False:
    sys.exit("SD_SWAP_BUILD_ON must be configured with -Dsd-oxide=true and SD_SWAP_BUILD_OFF without")
def tally(r, prefix):
    passed = sum(1 for v in r.values() if v in ("OK", "EXPECTEDFAIL"))
    skipped = sum(1 for v in r.values() if v == "SKIP")
    return '"%s_tests":%d,"%s_passed":%d,"%s_failed":%d,"%s_skipped":%d' % (
        prefix, len(r), prefix, passed, prefix, len(r) - passed - skipped, prefix, skipped)
different = sum(1 for name in set(on) | set(off) if on.get(name) != off.get(name))
print("%s,%s,\"different\":%d" % (tally(on, "on"), tally(off, "off"), different))
PY
    )
    if [ -n "$counts" ]; then
        record swap-tests "upstream ${tag:-v263} meson test" "the same tests with -Dsd-oxide=false" "$counts"
    else
        out="" failed "the results of upstream's tests cannot be read"
    fi
fi

# 5c. The libsystemd track: the Rust libsystemd.so.0 (sd-daemon, sd-id128,
#     sd-login, sd-path and sd-journal's sending so far, and the parts that are not exported yet) against
#     v263's, by the same generated calls into both
#     (tools/oracle/libsystemd-driver.c and the *-oracle.c next to it), by
#     its ELF interface, and by real programs run on both.
if [ -n "${SD_ORACLE_LIBSYSTEMD:-}" ]; then
    for api in id128 daemon bus_names bus_message json login device path journal_send; do
        run_test -p libsystemd --test "${api}_differential"
        counts=$(printf '%s\n' "$out" | awk '/compared [0-9]+ cases, [0-9]+ differences$/ { c += $(NF-3); d += $(NF-1); n++ } END { if (n) printf "\"cases\":%d,\"differences\":%d,\"tests\":%d", c, d, n }')
        if [ -n "$counts" ] && ! printf '%s\n' "$out" | grep -q 'test result: FAILED'; then
            record "libsystemd-$api-diff" "generated seed=${SD_ORACLE_SEED:-default}" "${tag:-v263} libsystemd.so.0" "$counts"
        else
            no_result "libsystemd $api differential test"
        fi
    done
    if out=$(tools/build-libsystemd.sh >/dev/null && tools/check-libsystemd-abi.sh "$SD_ORACLE_LIBSYSTEMD/libsystemd.so.0"); then
        counts=$(printf '%s\n' "$out" | sed -n 's/^abi: soname \([^,]*\), \([0-9]*\) of upstream.s \([0-9]*\) functions exported, \([0-9]*\) version nodes, \([0-9]*\) differences$/"soname":"\1","exported":\2,"upstream_exported":\3,"version_nodes":\4,"differences":\5/p')
        if [ -n "$counts" ]; then
            record libsystemd-abi "target/libsystemd/libsystemd.so.0" "readelf of ${tag:-v263} libsystemd.so.0" "$counts"
        else
            failed "the ABI check of the Rust libsystemd.so.0 produced no result"
        fi
    else
        failed "the ABI check of the Rust libsystemd.so.0 failed"
    fi
    if [ -n "${SD_SWAP_BUILD_ON:-}" ] && [ -n "${SD_SWAP_BUILD_OFF:-}" ]; then
        test_failed=""
        out=$(tools/libsystemd-programs.py "$SD_SWAP_BUILD_OFF" "$SD_SWAP_BUILD_ON" 2>&1) || test_failed=1
        [ -z "$test_failed" ] || failed "tools/libsystemd-programs.py failed"
        counts=$(printf '%s\n' "$out" | sed -n 's/^programs: \([0-9]*\) runs compared, \([0-9]*\) differences$/"runs":\1,"differences":\2/p')
        if [ -n "$counts" ]; then
            record libsystemd-programs "man example, systemd-notify, systemd-socket-activate with a service" "the same runs on ${tag:-v263} C" "$counts"
        else
            no_result "tools/libsystemd-programs.py"
        fi
    fi
fi

# 6. Progress: how much of upstream has a port, and how much of our Rust
#    Verus checks. tools/progress.py counts both; docs/progress.md says
#    how.
out=$(tools/progress.py --check 2>&1) || failed "tools/progress.py --check failed"
out=$(tools/progress.py --json) || failed "tools/progress.py --json failed"
printf '%s\n' "$out" | record_progress
case $out in *'"verus":"failed'*) out="" failed "tools/verus.sh failed" ;; esac

# 7. The "Status" figures and the graph of README.md, from the rows above.
if [ -s "$failures" ]; then
    echo "stats.sh: $(wc -l <"$failures") failed, do not commit these rows:" >&2
    sed 's/^/  /' "$failures" >&2
    exit 1
fi
[ -n "$to" ] && exit 0
tools/readme-status.py --write ||
    echo "tools/readme-status.py --write failed: the README's figures are not updated" >&2
