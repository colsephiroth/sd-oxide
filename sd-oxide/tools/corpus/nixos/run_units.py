#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Evaluate units.nix over all enable options, in batches, bisecting failures.

Usage: run_units.py NIXPKGS ENABLES_JSON OUT_JSON
Writes OUT_JSON and OUT_JSON.fails (options whose system does not evaluate).
"""
import json, subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor
nixpkgs, enables, out = sys.argv[1], sys.argv[2], sys.argv[3]
opts = [''] + json.load(open(enables))
here = os.path.dirname(os.path.abspath(__file__))

def ev(batch):
    r = subprocess.run(['nix-instantiate', '--eval', '--strict', '--json',
                        '--option', 'allow-import-from-derivation', 'false',
                        os.path.join(here, 'units.nix'), '--arg', 'nixpkgs', nixpkgs,
                        '--argstr', 'optsJson', json.dumps(batch)] , capture_output=True, text=True)
    return r

def run(batch):
    r = ev(batch)
    if r.returncode == 0:
        return json.loads(r.stdout), []
    if len(batch) == 1:
        return [], [(batch[0], r.stderr.strip().splitlines()[-1:] )]
    m = len(batch) // 2
    a, fa = run(batch[:m]); b, fb = run(batch[m:])
    return a + b, fa + fb

batches = [opts[i:i + 25] for i in range(0, len(opts), 25)]
res, fails = [], []
with ThreadPoolExecutor(4) as ex:
    for i, (r, f) in enumerate(ex.map(run, batches)):
        res += r; fails += f
        print('batch %d/%d, %d ok, %d failed' % (i + 1, len(batches), len(res), len(fails)), flush=True)
json.dump(res, open(out, 'w'))
json.dump(fails, open(out + '.fails', 'w'), indent=0)
