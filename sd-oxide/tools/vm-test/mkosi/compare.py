#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""compare.py RESULTS_DIR [--all]: compares the two variants of one run.

RESULTS_DIR is /work/results/TAG, as run-tests.sh and smoke.sh leave it.
Prints Markdown: the counts per variant, every test whose result, or whose
subtest results, differ between "off" and "on", the tests that failed or were
skipped on both, and what has not run. --all adds the full table.

Exit status: 0 no difference, 1 at least one test differs, 2 nothing to
compare. A test that has a result in one variant only counts as "not run",
not as a difference.
"""

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

WORDS = {'OK': 'pass', 'EXPECTEDFAIL': 'pass', 'SKIP': 'skip', 'FAIL': 'FAIL', 'TIMEOUT': 'TIMEOUT'}
TAP = re.compile(r'^(not )?ok\b\s*\d*\s*(?:- )?(.*?)(?:\s+#\s*(SKIP|TODO)\b.*)?$', re.I)


def load(directory: Path) -> dict:
    results = {}
    for path in sorted(directory.glob('*.json')):
        for line in path.read_text(errors='replace').splitlines():
            if not line.strip():
                continue
            entry = json.loads(line)
            subtests = {}
            for text in entry.get('stdout', '').splitlines():
                if m := TAP.match(text.strip()):
                    state = 'skip' if (m[3] or '').upper() == 'SKIP' else 'FAIL' if m[1] else 'pass'
                    subtests[m[2]] = state
            results[path.stem] = {
                'result': WORDS.get(entry['result'], entry['result']),
                'duration': entry.get('duration', 0),
                'subtests': subtests,
            }
    return results


def smoke(path: Path) -> None:
    rows = [line.split('\t') for line in path.read_text().splitlines()]
    print('## Smoke boots\n')
    print('| Variant | Boots | Passed | Waited for a job |')
    print('|---|---|---|---|')
    for v in ('off', 'on'):
        mine = [r for r in rows if r[0] == v]
        waits = Counter(r[4] for r in mine if r[4] != '-')
        text = ', '.join(f'{n} ({unit})' for unit, n in waits.items()) or '0'
        print(f'| {v} | {len(mine)} | {sum(r[2] == "pass" for r in mine)} | {text} |')
    print()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('results', type=Path)
    parser.add_argument('--all', action='store_true', help='print the full table too')
    args = parser.parse_args()

    if (args.results / 'commit').exists():
        print(f'Commit {(args.results / "commit").read_text().strip()}.\n')
    if (args.results / 'smoke.tsv').exists():
        smoke(args.results / 'smoke.tsv')

    off, on = load(args.results / 'off'), load(args.results / 'on')
    both = sorted(off.keys() & on.keys())
    if not both:
        print('No test has a result in both variants.')
        return 2

    print('## Integration tests\n')
    states = ['pass', 'FAIL', 'TIMEOUT', 'skip']
    states += sorted({r['result'] for r in [*off.values(), *on.values()]} - set(states))
    print('| Variant | Ran | ' + ' | '.join(states) + ' |')
    print('|---' * (len(states) + 2) + '|')
    for v, results in (('off', off), ('on', on)):
        count = Counter(r['result'] for r in results.values())
        print(f'| {v} | {len(results)} | ' + ' | '.join(str(count[s]) for s in states) + ' |')
    print()

    differ = []
    for name in both:
        a, b = off[name], on[name]
        subs = []
        for sub in sorted(a['subtests'].keys() | b['subtests'].keys()):
            x, y = a['subtests'].get(sub, 'absent'), b['subtests'].get(sub, 'absent')
            if x != y and 'absent' not in (x, y):
                subs.append(f'{sub}: {x} / {y}')
        # A test that broke off early reports fewer subtests.
        for only, here, there in (('off', a, b), ('on', b, a)):
            if names := sorted(here['subtests'].keys() - there['subtests'].keys()):
                subs.append(f'{len(names)} only in {only}: {", ".join(names[:3])}{", ..." if names[3:] else ""}')
        if a['result'] != b['result'] or subs:
            differ.append((name, a['result'], b['result'], '; '.join(subs)))
    print(f'Tests that differ between off and on: {len(differ)} of {len(both)}.\n')
    if differ:
        print('| Test | off | on | Subtests (off / on) |')
        print('|---|---|---|---|')
        for row in differ:
            print('| ' + ' | '.join(row) + ' |')
        print()

    changed = {row[0] for row in differ}
    for state in states[1:]:
        same = [n for n in both if n not in changed and off[n]['result'] == state]
        if same:
            print(f'{state} on both ({len(same)}): {", ".join(same)}.\n')

    wanted = args.results / 'tests'
    names = set(wanted.read_text().split()) if wanted.exists() else set()
    missing = sorted((names | off.keys() | on.keys()) - set(both))
    if missing:
        print(f'Not run on both ({len(missing)}): {", ".join(missing)}.\n')

    if args.all:
        print('| Test | off | on | off, s | on, s |')
        print('|---|---|---|---|---|')
        for n in both:
            a, b = off[n], on[n]
            print(f'| {n} | {a["result"]} | {b["result"]} | {a["duration"]:.0f} | {b["duration"]:.0f} |')
    return 1 if differ else 0


if __name__ == '__main__':
    sys.exit(main())
