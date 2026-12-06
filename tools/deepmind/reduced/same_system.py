#!/usr/bin/env python3
"""Screen DeepMind's segmented, one-sided, word-run and odometer reductions for pairs of machines with the
same reduced system. Step 1: similarity of the computable definitions (8-token shingles, Jaccard >= 0.6).
Step 2, for pairs above 0.8: (a) the computable definitions (types, step maps, start state) compared after
renaming every inductive constructor to its position; (b) the whole proof files compared line by line after
removing the machine table and the machine's name. A pair whose files differ only in the table halts
together if the proof gives a computable map (F03, tools/deepmind/wordrun/f03/); a pair with the same map
but a different start does not, unless the two orbits meet.
usage: same_system.py CRYPTIDS_CHECKOUT OUT.json"""
import re, os, glob, json, sys, itertools, difflib
from lean_extract import extract
A = os.path.join(sys.argv[1], 'BusyBeaver/BB6/Accelerations/')
KINDS = ['SegmentedReduction', 'OneSidedWordStackReduction', 'WordRunReduction', 'OdometerReduction']


def files_of(kind, m):
    stem = A + kind + '/M_' + m.replace('---', 'HHH')
    return sorted(glob.glob(stem + '/*.lean')) + [stem + '.lean']


def dyn(kind, m):
    t = '\n'.join(extract(files_of(kind, m)))
    t = re.sub(r'/-.*?-/', '', t, flags=re.S)
    t = re.sub(r'--[^\n]*', '', t).replace(m.replace('---', 'HHH'), 'MACH').replace(m, 'MACH')
    ren = {}
    for name, body in re.findall(r'inductive (\w+)[^\n]*\n((?:\s+\|[^\n]*\n)+)', t + '\n'):
        for i, c in enumerate(re.findall(r'\|\s*(\w+)', body)):
            ren[c] = f'{name}_C{i}'
    for c in sorted(ren, key=len, reverse=True):
        t = re.sub(r'(?<![\w])\.?' + re.escape(c) + r'(?![\w])', ren[c], t)
    return re.sub(r'\s+', ' ', t)


def lines(kind, m):
    t = ''.join(open(f).read() for f in files_of(kind, m) if os.path.exists(f))
    t = t.replace(m.replace('---', 'HHH'), 'MACH').replace(m, 'MACH')
    return [l for l in t.split('\n') if 'Stmt.write' not in l and '=> none' not in l]


def shingles(s, k=8):
    t = re.findall(r'\w+|[^\s\w]', s)
    return set(tuple(t[i:i + k]) for i in range(len(t) - k + 1))


keys = [(k, os.path.basename(f)[2:-5].replace('HHH', '---')) for k in KINDS for f in glob.glob(A + k + '/M_*.lean')]
D = {key: dyn(*key) for key in keys}
SH = {key: shingles(D[key]) for key in keys if len(D[key]) > 200}
out = []
for a, b in itertools.combinations(sorted(SH), 2):
    j = len(SH[a] & SH[b]) / len(SH[a] | SH[b])
    if j < 0.8:
        continue
    la, lb = lines(*a), lines(*b)
    nd = sum(1 for l in difflib.unified_diff(la, lb, n=0, lineterm='') if l[:1] in '+-' and l[:3] not in ('+++', '---'))
    out.append(dict(a=a[1], b=b[1], kind=a[0], jaccard=round(j, 3), same_computable_defs=D[a] == D[b], differing_lines=nd))
out.sort(key=lambda r: r['differing_lines'])
json.dump(out, open(sys.argv[2], 'w'), indent=1)
for r in out[:15]:
    print(r)
