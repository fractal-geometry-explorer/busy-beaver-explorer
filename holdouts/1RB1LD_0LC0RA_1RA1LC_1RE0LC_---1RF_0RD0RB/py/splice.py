#!/usr/bin/env python3
"""Spliced tapes: does the machine halt from a random region with a given number of tail copies?

A region is a random walk of 200 runs in the graph of the 4-run windows of two real tapes. Usage, with rsim
compiled from ../c/rsim.cpp and the two tapes as plain run lists (dump lines T of rsim, without the first three
fields; '.' = empty run):

    python3 splice.py RSIM TAPE1 TAPE2 SEED TAIL NTAPES TICKS

The table in the README: TAPE1 = tick 600, TAPE2 = tick 117,000, 300 tapes, 10,000 ticks and
(SEED, TAIL) = (2, 1), (3, 2), (4, 3), (5, 5), (1, 200).
"""
import collections, os, random, re, subprocess, sys, tempfile

RSIM, F1, F2, SEED, NT, N, TK = sys.argv[1:4] + [int(x) for x in sys.argv[4:]]
random.seed(SEED)


def region(f):
    t = open(f).read().split()
    while t[-1] in ('1', '.'):
        t.pop()
    return t


W = collections.defaultdict(set)
for t in (region(F1), region(F2)):
    for i in range(len(t)-3):
        W[tuple(t[i:i+3])].add(t[i+3])
changed = True
while changed:                      # drop windows that cannot be continued
    changed = False
    for k in list(W):
        W[k] = {x for x in W[k] if k[1:]+(x,) in W}
        if not W[k]:
            del W[k]
            changed = True
keys, gains, halts = sorted(W), [], []
with tempfile.TemporaryDirectory() as d:
    f, g = os.path.join(d, 'i'), os.path.join(d, 'o')
    for _ in range(N):
        w = list(random.choice(keys))
        while len(w) < 200:
            w.append(random.choice(sorted(W[tuple(w[-3:])])))
        open(f, 'w').write(' '.join(['8']+w+['1']*NT))
        out = subprocess.run([RSIM, str(TK), g, str(TK)], env=dict(os.environ, INIT=f),
                             capture_output=True, text=True).stdout
        m = re.search(r'HALT at tick (\d+)', out)
        if m:
            halts.append(int(m.group(1)))
            continue
        t = [l for l in open(g) if l.startswith('T')][-1].split()[3:]
        while t[-1] == '.':
            t.pop()
        n = 0
        while t[-1-n] == '1':
            n += 1
        gains.append(n-NT)
gains.sort()
print(f'tail {NT}: {N} tapes, {TK} ticks, {len(halts)} halts (last at tick {max(halts, default=None)}), '
      f'tail gain of the others {gains[0]} / {gains[len(gains)//2]} / {gains[-1]}')
