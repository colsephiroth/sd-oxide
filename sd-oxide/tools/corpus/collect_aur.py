#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Collect unit files from the AUR, through GitHub's mirror of it.

github.com/archlinux/aur holds every AUR package base as a branch. A bare,
blobless, depth-1 clone of all branches brings only commits and trees; the
matching unit file blobs are then fetched in batches. Nothing from the AUR is
built or run. Writes the same layout as collect.py (blobs/<sha256> and
provenance.jsonl), with source "aur", release the date of the run, package
the package base and version its branch tip commit.

Usage: collect_aur.py OUT WORKDIR [--batch N]
"""
import argparse, datetime, hashlib, json, os, re, subprocess, sys

URL = 'https://github.com/archlinux/aur'
UNIT = r'\.(service|socket|timer|mount|automount|path|target|slice|swap|scope)'
# Package files sit at the top of each branch; drop-ins may sit in a .d/ dir.
MATCH = re.compile(r'^(?:[^/]+/)*[^/]*' + UNIT + r'$|^(?:[^/]+/)*[^/]+' + UNIT + r'\.d/[^/]+\.conf$')


def git(wd, *a, check=True, inp=None):
    return subprocess.run(['git', '-C', wd] + list(a), check=check, capture_output=True, input=inp).stdout


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('out')
    ap.add_argument('work')
    ap.add_argument('--batch', type=int, default=2000)
    a = ap.parse_args()
    wd = os.path.join(a.work, 'aur.git')
    if not os.path.isdir(wd):
        subprocess.run(['git', 'clone', '--bare', '--filter=blob:none', '--depth', '1',
                        '--no-single-branch', URL, wd], check=True)
    release = datetime.date.today().strftime('%Y%m%d')
    refs = git(wd, 'for-each-ref', '--format=%(objectname) %(refname:strip=2)', 'refs/heads/').decode().split('\n')
    refs = [r for r in refs if r]
    # One long-lived cat-file reads every commit and tree: a git process per
    # branch takes over an hour, since each one parses the refs and the
    # shallow list again.
    cat = subprocess.Popen(['git', '-C', wd, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def obj(oid):
        cat.stdin.write(oid.encode() + b'\n')
        cat.stdin.flush()
        head = cat.stdout.readline().split()
        if len(head) != 3:
            return None, b''
        data = cat.stdout.read(int(head[2]))
        cat.stdout.read(1)
        return head[1].decode(), data

    def walk(tree, prefix):
        typ, data = obj(tree)
        if typ != 'tree':
            return
        i = 0
        while i < len(data):
            sp = data.index(b' ', i)
            nul = data.index(b'\0', sp)
            mode = data[i:sp].decode().rjust(6, '0')
            path = prefix + data[sp + 1:nul].decode('utf-8', 'surrogateescape')
            oid = data[nul + 1:nul + 21].hex()
            i = nul + 21
            if mode == '040000':
                yield from walk(oid, path + '/')
            elif mode != '160000':
                yield mode, oid, path

    want = []  # (package, commit, mode, oid, path)
    for n, line in enumerate(refs):
        commit, pkg = line.split(' ', 1)
        typ, data = obj(commit)
        if typ != 'commit' or not data.startswith(b'tree '):
            continue
        for mode, oid, path in walk(data[5:45].decode(), ''):
            if MATCH.match(path):
                want.append((pkg, commit, mode, oid, path))
        if n % 20000 == 0:
            print('aur: read %d/%d branches' % (n, len(refs)), flush=True)
    cat.stdin.close()
    cat.wait()
    print('aur: %d branches, %d matching files' % (len(refs), len(want)), flush=True)
    oids = sorted({w[3] for w in want})
    have = git(wd, 'cat-file', '--batch-check', '--batch-all-objects').decode()
    have = {l.split()[0] for l in have.split('\n') if l}
    oids = [o for o in oids if o not in have]
    for i in range(0, len(oids), a.batch):
        # The fetch git itself runs for objects missing from a partial clone.
        r = subprocess.run(['git', '-C', wd, '-c', 'fetch.negotiationAlgorithm=noop', 'fetch', 'origin',
                            '--quiet', '--no-tags', '--no-write-fetch-head', '--recurse-submodules=no',
                            '--filter=blob:none', '--stdin'],
                           input='\n'.join(oids[i:i + a.batch]).encode() + b'\n')
        print('aur: fetched blobs %d/%d%s' % (min(i + a.batch, len(oids)), len(oids),
                                              '' if r.returncode == 0 else ' (fetch failed)'), flush=True)
    os.makedirs(os.path.join(a.out, 'blobs'), exist_ok=True)
    n = missing = 0
    cat = subprocess.Popen(['git', '-C', wd, '-c', 'promisor.quiet=true', 'cat-file', '--batch'],
                           stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                           env=dict(os.environ, GIT_NO_LAZY_FETCH='1'))
    with open(os.path.join(a.out, 'provenance.jsonl'), 'a') as prov:
        for pkg, commit, mode, oid, path in want:
            cat.stdin.write(oid.encode() + b'\n')
            cat.stdin.flush()
            head = cat.stdout.readline().split()
            if len(head) != 3:
                missing += 1
                continue
            data = cat.stdout.read(int(head[2]))
            cat.stdout.read(1)
            row = dict(source='aur', release=release, version=commit, package=pkg,
                       path=path, mode=mode[-3:])
            if mode == '120000':
                row.update(type='symlink', target=data.decode('utf-8', 'surrogateescape'))
            else:
                h = hashlib.sha256(data).hexdigest()
                b = os.path.join(a.out, 'blobs', h)
                if not os.path.exists(b):
                    with open(b, 'wb') as f:
                        f.write(data)
                row.update(type='file', sha256=h, size=len(data))
            prov.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + '\n')
            n += 1
    cat.stdin.close()
    cat.wait()
    print('aur: %d entries, %d blobs missing' % (n, missing))


if __name__ == '__main__':
    main()
