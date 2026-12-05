#!/usr/bin/env python3
"""Refreshed neighbour screen (5 December 2026): open holdouts one transition from ANY proved table.

usage: python3 tools/deepmind/neighbours/refresh.py BUSYCOQ_VERIFY CRYPTIDS_BB6 OUT.json
  BUSYCOQ_VERIFY  verify/ folder of ccz181078/busycoq, branch BB6 (69c20cb used here)
  CRYPTIDS_BB6    BusyBeaver/BB6 folder of google-deepmind/cryptids (main ab67d84 used here)

Proved tables come from three places:
  * every 6-state table string in busycoq's verify/*.v, tagged by file;
  * every cryptids BB6 NonHalt/Halt module (M_<table>.lean);
  * every holdout decided in this repository (status.json decision nonhalting/halts).
Files that only *name* holdouts are not proofs and are dropped: busycoq's equivalence lists (Eqv*.v), the AntiHydra
and CubicCap reductions, and any busycoq file that contains an open holdout itself (start A, up to renaming and mirror).
A file listing more than 20 tables is a decider list ("bulk"); the rest are individual proofs.

The open holdouts are the 608 of BB6_holdouts_608.txt not decided here. Matching is screen.py's: all 720 renamings,
with and without mirror, start state free. OUT.json holds every match with distance <= 1, with "bulk" and
"start" (the proved table's state that the holdout's start becomes; "A" means the proof is for the same start).
"""
import collections
import glob
import itertools
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from screen import transform, slots  # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..')
P = re.compile(r'(?:[01][LR][A-FHZ]|---|HHH){2}(?:_(?:[01][LR][A-FHZ]|---|HHH){2}){5}')
NOT_PROOFS = ('Eqv', 'AntiHydra', 'CubicCap')


def norm(t):
    return re.sub(r'[01][LR][HZ]|HHH', '---', t)


def collect(verify, cryptids):
    src = collections.defaultdict(set)
    for f in glob.glob(os.path.join(verify, '**', '*.v'), recursive=True):
        txt = open(f, errors='ignore').read()
        for t in set(P.findall(txt)):
            src[norm(t)].add('busycoq:' + os.path.relpath(f, verify))
    for f in glob.glob(os.path.join(cryptids, '*', 'M_*.lean')):
        t = os.path.basename(f)[2:-5]
        if P.fullmatch(t):
            src[norm(t)].add('cryptids:' + os.path.relpath(f, cryptids))
    for f in glob.glob(os.path.join(ROOT, 'holdouts', '*', 'status.json')):
        s = json.load(open(f))
        if s.get('decision') in ('nonhalting', 'halts'):
            src[s['machine']].add('here:%s:%s' % (s['decision'], s.get('decision_level')))
    return src


def screen(src, holdouts):
    idx = collections.defaultdict(list)
    for d in src:
        s = slots(d)
        for i in range(12):
            idx['|'.join(s[:i] + ['*'] + s[i + 1:])].append(d)
    res = []
    for h in holdouts:
        seen = set()
        for perm in itertools.permutations(range(6)):
            for flip in (0, 1):
                t = transform(h, perm, flip)
                s = slots(t)
                for i in range(12):
                    for d in idx.get('|'.join(s[:i] + ['*'] + s[i + 1:]), []):
                        if (d, t) in seen:
                            continue
                        seen.add((d, t))
                        sd = slots(d)
                        diff = [x for x in range(12) if sd[x] != s[x]]
                        res.append({"holdout": h, "frame": t, "start": "ABCDEF"[perm[0]], "mirror": bool(flip),
                                    "proved": d, "sources": sorted(src[d]),
                                    "changed": [{"slot": "ABCDEF"[x // 2] + str(x % 2), "proved": sd[x],
                                                 "holdout": s[x]} for x in diff]})
    return res


def main(verify, cryptids, out):
    H = [l.split()[-1] for l in open(os.path.join(ROOT, 'BB6_holdouts_608.txt')) if l.strip()] \
        if os.path.exists(os.path.join(ROOT, 'BB6_holdouts_608.txt')) else \
        [l.split()[-1] for l in open('/mnt/project-files/BB6_holdouts_608.txt') if l.strip()]
    dec = {}
    for f in glob.glob(os.path.join(ROOT, 'holdouts', '*', 'status.json')):
        s = json.load(open(f))
        dec[s['machine']] = s.get('decision')
    open_ = [h for h in H if dec.get(h) not in ('nonhalting', 'halts')]
    src = collect(verify, cryptids)
    res = screen(src, open_)
    bad = {s for r in res if not r['changed'] and r['start'] == 'A' for s in r['sources'] if s.startswith('busycoq')}
    bad |= {s for r in res for s in r['sources'] if s.split(':')[1].split('/')[-1].startswith(NOT_PROOFS)}
    size = collections.Counter(s for v in src.values() for s in v)
    out_ = []
    for r in res:
        r['sources'] = [s for s in r['sources'] if s not in bad]
        if not r['sources']:
            continue
        r['bulk'] = all(size[s] > 20 for s in r['sources'])
        out_.append(r)
    json.dump({"open": len(open_), "proved_tables": len(src), "dropped_files": sorted(bad), "matches": out_},
              open(out, 'w'), indent=1)
    one = [r for r in out_ if r['changed']]
    print(len(open_), 'open;', len(src), 'tables;', len({r['holdout'] for r in one}), 'holdouts one transition away;',
          len({r['holdout'] for r in one if not r['bulk']}), 'with an individual proof;',
          len({r['holdout'] for r in one if not r['bulk'] and r['start'] == 'A'}), 'of them from the same start')


if __name__ == '__main__':
    main(*sys.argv[1:4])
