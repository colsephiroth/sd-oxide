#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Turn run_units.py output into corpus rows, and fetch package unit files.

NixOS writes most of its units from module options at build time, so they
are not in any package. run_units.py evaluates one system per `enable`
option and records the text of every unit; this script stores each distinct
(name, text) once, under the option that first produced it ("base" for the
system with nothing enabled), treating texts that differ only in /nix/store
hashes as the same. It then fetches, from the binary cache, every
package a system links units from (systemd.packages) and keeps the files
under lib/systemd/{system,user}/. Nothing is built, installed or run.

Usage: collect_nixos.py OUT RELEASE REVISION UNITS_JSON [--jobs N]
Writes the same layout as collect.py (blobs/<sha256> and provenance.jsonl).
"""
import argparse, hashlib, io, json, lzma, os, re, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor

CACHE = 'https://cache.nixos.org'
STORE_PATH = re.compile(r'^/nix/store/[0-9a-z]{32}-[^/]+')
STORE_HASH = re.compile(r'/nix/store/[0-9a-z]{32}-')
UNIT_DIR = re.compile(r'^lib/systemd/(?:system|user)/.')
LOCK = threading.Lock()


def curl(url):
    return subprocess.run(['curl', '-sfL', '--retry', '4', '--retry-delay', '3', '-m', '1800', url],
                          capture_output=True, check=True).stdout


def nar_entries(data):
    """Yield (path, type, executable, payload) for every node of a NAR."""
    pos = 0

    def num():
        nonlocal pos
        v = int.from_bytes(data[pos:pos + 8], 'little')
        pos += 8
        return v

    def s():
        nonlocal pos
        n = num()
        v = data[pos:pos + n]
        pos += n + (-n % 8)
        return v

    def expect(tok):
        got = s()
        if got != tok:
            raise ValueError('NAR: expected %r, got %r' % (tok, got[:40]))

    def node(path):
        expect(b'(')
        expect(b'type')
        t = s()
        if t == b'regular':
            ex, tok = False, s()
            if tok == b'executable':
                s()
                ex, tok = True, s()
            if tok != b'contents':
                raise ValueError('NAR: bad regular node')
            yield path, 'file', ex, s()
            expect(b')')
        elif t == b'symlink':
            expect(b'target')
            yield path, 'symlink', False, s()
            expect(b')')
        elif t == b'directory':
            while True:
                tok = s()
                if tok == b')':
                    break
                if tok != b'entry':
                    raise ValueError('NAR: bad directory')
                expect(b'(')
                expect(b'name')
                name = s().decode('utf-8', 'surrogateescape')
                expect(b'node')
                yield from node(path + '/' + name if path else name)
                expect(b')')
        else:
            raise ValueError('NAR: unknown node type %r' % t)

    expect(b'nix-archive-1')
    yield from node('')


class Store:
    def __init__(self, out):
        self.out = out
        os.makedirs(os.path.join(out, 'blobs'), exist_ok=True)
        self.prov = open(os.path.join(out, 'provenance.jsonl'), 'a')

    def add(self, row, payload=None):
        if payload is not None:
            h = hashlib.sha256(payload).hexdigest()
            b = os.path.join(self.out, 'blobs', h)
            if not os.path.exists(b):
                with open(b + '.tmp', 'wb') as f:
                    f.write(payload)
                os.replace(b + '.tmp', b)
            row.update(sha256=h, size=len(payload))
        with LOCK:
            self.prov.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + '\n')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('out')
    ap.add_argument('release')
    ap.add_argument('revision')
    ap.add_argument('units')
    ap.add_argument('--jobs', type=int, default=8)
    a = ap.parse_args()
    store = Store(a.out)
    base = dict(source='nixos', release=a.release, version=a.revision)
    seen, n, pkgs = set(), 0, set()
    results = json.load(open(a.units))
    results.sort(key=lambda r: (r['opt'] != '', r['opt']))
    for r in results:
        opt = r['opt'].replace('\t', '.') or 'base'
        for kind, d in (('system', r['system']), ('user', r['user'])):
            for u in d or []:
                # Store hashes change whenever any input does (restart
                # triggers, config files), so count a unit that differs from
                # one already kept only in its store hashes as the same unit.
                key = (kind, u['name'], STORE_HASH.sub('/nix/store/H-', u['text']))
                if key in seen:
                    continue
                seen.add(key)
                store.add(dict(base, package=opt, path='/etc/systemd/%s/%s' % (kind, u['name']),
                               type='file', mode='644'), u['text'].encode())
                n += 1
        pkgs.update(r['packages'] or [])
    print('nixos: %d generated units from %d systems' % (n, len(results)), flush=True)

    count = [0, 0, 0]

    def one(sp):
        found = set()
        name = sp.rsplit('/', 1)[-1]
        h, pname = name.split('-', 1)
        try:
            info = curl('%s/%s.narinfo' % (CACHE, h)).decode()
            kv = dict(l.split(': ', 1) for l in info.splitlines() if ': ' in l)
            nar = curl('%s/%s' % (CACHE, kv['URL']))
            comp = kv.get('Compression', 'none')
            if comp == 'xz':
                nar = lzma.decompress(nar)
            elif comp == 'zstd':
                import zstandard
                nar = zstandard.ZstdDecompressor().stream_reader(io.BytesIO(nar)).read()
            elif comp != 'none':
                raise ValueError('compression %s' % comp)
            k = 0
            for path, typ, ex, payload in nar_entries(nar):
                if not UNIT_DIR.match(path):
                    continue
                row = dict(base, package=pname, version=h, path='/' + path,
                           mode='755' if ex else '644', type=typ)
                if typ == 'symlink':
                    row['target'] = payload.decode('utf-8', 'surrogateescape')
                    store.add(row)
                    m = STORE_PATH.match(row['target'])
                    if m:
                        found.add(m.group(0))
                else:
                    store.add(row, payload)
                k += 1
            with LOCK:
                count[0] += 1
                count[1] += k
            return found
        except Exception as e:
            with LOCK:
                count[2] += 1
            print('FAIL %s: %s' % (sp, e), file=sys.stderr, flush=True)
            return set()

    # Units in one output often link into another output or package; follow
    # those links until no new store path turns up.
    done, todo = set(), set(pkgs)
    while todo:
        done |= todo
        with ThreadPoolExecutor(a.jobs) as ex:
            todo = set().union(*ex.map(one, sorted(todo))) - done
    print('nixos: %d packages, %d package entries, %d failures' % tuple(count))


if __name__ == '__main__':
    main()
