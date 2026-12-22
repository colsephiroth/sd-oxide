#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Check the TLA+ design models under models/ with TLC.

    tools/check-models.py [--mutants]

For models/job-merge:

  claims      JobTypes.tla: the claims of the comment above
              job_merging_table in src/core/job.c, as assumptions, for
              every type and every state of a unit
  transaction JobMerge.cfg: jobs merged in any order in one state give the
              same job
  installed   JobMergeInstalled.cfg: what still holds when the state
              changes between merges
  order       JobMergeInstalledOrder.cfg: TLC must find the order of
              merging to matter there; the step fails if it does not
  table       JobTypesDump.tla against the C functions of a 263 build:
              every value of the model's functions is the one
              tools/oracle/job-type-oracle.c prints
  mutants     with --mutants: every other value in every entry of the
              table, and changes to the collapsing, one at a time. Each
              must fail `claims` or `table`. Prints how many the claims
              catch by themselves.

Environment:
  TLA2TOOLS            tla2tools.jar (default: /opt/tla/tla2tools.jar)
  JAVA                 the java binary (default: java)
  SD_ORACLE_JOB_TYPE   the oracle (tools/oracle/build-job-type-oracle.sh).
                       Without it `table` is skipped, and the script says
                       so: the model is then checked against itself only.

Exit status: 0 if every step that ran passed, 1 otherwise. TLC writes its
state files into a temporary directory that is removed afterwards.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
MODEL_DIR = os.path.join(os.path.dirname(HERE), "models", "job-merge")
JAR = os.environ.get("TLA2TOOLS", "/opt/tla/tla2tools.jar")
JAVA = os.environ.get("JAVA", "java")
ORACLE = os.environ.get("SD_ORACLE_JOB_TYPE")

TABLE_VALUES = ['None', '"start"', '"verify-active"', '"stop"', '"reload"', '"restart"', '"reload-or-start"']


def tlc(directory, module, config):
    """Runs TLC on a copy of the model in `directory`; returns its output."""
    with tempfile.TemporaryDirectory() as meta:
        r = subprocess.run(
            [JAVA, "-XX:+UseParallelGC", "-cp", JAR, "tlc2.TLC", "-workers", "1", "-metadir", meta,
             "-config", config, module],
            cwd=directory, capture_output=True, text=True)
    return r.stdout + r.stderr


def passed(out):
    return "Model checking completed. No error has been found." in out


def states(out):
    m = re.search(r"(\d+) states generated, (\d+) distinct states found", out)
    return "%s distinct states" % m.group(2) if m else "no states"


def dump(out):
    """The tuples JobTypesDump.tla printed, as the oracle's lines."""
    # TLC breaks a long tuple over several lines.
    return {" ".join(re.findall(r'"([^"]*)"', t)) for t in re.findall(r"<<(.*?)>>", out, re.S)}


def oracle_lines():
    r = subprocess.run([ORACLE], capture_output=True, text=True, check=True)
    return set(r.stdout.splitlines())


def table_differences(directory, want):
    """How the model's values differ from the oracle's: a count, and one."""
    got = dump(tlc(directory, "JobTypesDump.tla", "JobTypesDump.cfg"))
    diff = sorted(got ^ want)
    return len(got), diff


def copy_model():
    d = tempfile.mkdtemp(prefix="sd-oxide-model-")
    for f in os.listdir(MODEL_DIR):
        shutil.copy(os.path.join(MODEL_DIR, f), d)
    return d


def mutants(source):
    """(name, changed source) for each planted change of JobTypes.tla."""
    start = source.index("MergingTable == <<")
    end = source.index(">>", start)
    entries = list(re.finditer(r'None|"[a-z-]+"', source[start:end]))
    assert len(entries) == 10, "the table has ten entries"
    for n, e in enumerate(entries):
        for v in TABLE_VALUES:
            if v == e.group(0):
                continue
            yield ("table entry %d: %s for %s" % (n + 1, v, e.group(0)),
                   source[:start + e.start()] + v + source[start + e.end():])
    changes = [
        ("try-restart collapses by active-or-reloading",
         't = "try-restart"     -> IF IsActiveOrActivating(s)', 't = "try-restart"     -> IF IsActiveOrReloading(s)'),
        ("try-reload collapses by active-or-activating",
         't = "try-reload"      -> IF IsActiveOrReloading(s)', 't = "try-reload"      -> IF IsActiveOrActivating(s)'),
        ("reload-or-start collapses by active-or-activating",
         't = "reload-or-start" -> IF IsActiveOrReloading(s)', 't = "reload-or-start" -> IF IsActiveOrActivating(s)'),
        ("reload-or-start collapses the other way round",
         'THEN "reload" ELSE "start"', 'THEN "start" ELSE "reload"'),
        ("try-restart gives start when not running", 'THEN "restart" ELSE "nop"', 'THEN "restart" ELSE "start"'),
        ("try-reload gives reload always", 'THEN "reload" ELSE "nop"', 'THEN "reload" ELSE "reload"'),
        ("refreshing does not count as active",
         'IsActiveOrReloading(s) == s \\in {"active", "reloading", "refreshing"}',
         'IsActiveOrReloading(s) == s \\in {"active", "reloading"}'),
        ("activating counts as active-or-reloading",
         'IsActiveOrReloading(s) == s \\in {"active", "reloading", "refreshing"}',
         'IsActiveOrReloading(s) == s \\in {"active", "reloading", "refreshing", "activating"}'),
        ("maintenance counts as active-or-activating",
         'IsActiveOrActivating(s) == s \\in {"active", "activating", "reloading", "refreshing"}',
         'IsActiveOrActivating(s) == s \\in {"active", "activating", "reloading", "refreshing", "maintenance"}'),
        ("equal types do not merge", "IF a = b THEN a", "IF a = b THEN None"),
        ("the index reads a row of the triangle backwards",
         "((hi - 1) * hi) \\div 2 + lo + 1", "((hi - 1) * hi) \\div 2 + (hi - 1 - lo) + 1"),
        ("the index takes the smaller type for the row",
         "MergingTable[((hi - 1) * hi) \\div 2 + lo + 1]", "MergingTable[((lo - 1) * lo) \\div 2 + hi + 1]"),
    ]
    for name, old, new in changes:
        assert source.count(old) == 1, name
        yield name, source.replace(old, new)


def main():
    want_mutants = "--mutants" in sys.argv[1:]
    if not os.path.exists(JAR):
        sys.exit("check-models.py: no tla2tools.jar at %s (set TLA2TOOLS)" % JAR)
    ok = True
    rows = []

    def row(step, good, detail):
        nonlocal ok
        ok = ok and good
        rows.append((step, "pass" if good else "FAIL", detail))

    d = copy_model()
    try:
        out = tlc(d, "JobTypes.tla", "JobTypes.cfg")
        row("claims", passed(out), "%d assumptions hold" % open(os.path.join(d, "JobTypes.tla")).read().count("\nASSUME ")
            if passed(out) else out.strip().splitlines()[-2])

        for step, config in (("transaction", "JobMerge.cfg"), ("installed", "JobMergeInstalled.cfg")):
            out = tlc(d, "JobMerge.tla", config)
            n = open(os.path.join(d, config)).read().split("INVARIANTS")[1].split()
            row(step, passed(out), "%d invariants, %s" % (len(n), states(out)) if passed(out)
                else next((l for l in out.splitlines() if l.startswith("Error:")), "TLC failed"))

        out = tlc(d, "JobMerge.tla", "JobMergeInstalledOrder.cfg")
        found = "Error: Invariant OrderDoesNotMatter is violated." in out
        row("order", found, "TLC finds the counterexample" if found else "no counterexample: the model or TLC changed")

        want = None
        if ORACLE:
            want = oracle_lines()
            n, diff = table_differences(d, want)
            row("table", not diff, "compared %d values, %d differences" % (n, len(diff)) + ("" if not diff else ": " + diff[0]))
        else:
            rows.append(("table", "skip", "SD_ORACLE_JOB_TYPE not set: not compared with the C code"))

        if want_mutants:
            source = open(os.path.join(MODEL_DIR, "JobTypes.tla")).read()
            total = by_claims = by_table = 0
            missed = []
            for name, changed in mutants(source):
                total += 1
                with open(os.path.join(d, "JobTypes.tla"), "w") as f:
                    f.write(changed)
                if not passed(tlc(d, "JobTypes.tla", "JobTypes.cfg")):
                    by_claims += 1
                elif want is not None and table_differences(d, want)[1]:
                    by_table += 1
                else:
                    missed.append(name)
            detail = "%d changes: %d fail the claims, %d more differ from the C code" % (total, by_claims, by_table)
            if missed:
                detail += ", %d noticed by nothing%s" % (len(missed), "" if want is not None else " (no oracle)")
            row("mutants", not missed or want is None, detail)
            for name in missed:
                print("not noticed: " + name)
    finally:
        shutil.rmtree(d, ignore_errors=True)

    print("%-12s %-6s %s" % ("STEP", "RESULT", "DETAIL"))
    for r in rows:
        print("%-12s %-6s %s" % r)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
