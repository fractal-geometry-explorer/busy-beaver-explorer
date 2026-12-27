#!/usr/bin/env python3
"""Stretch statistics from the output of c/rsim.cpp.

    g++ -O2 -o /tmp/rsim c/rsim.cpp
    /tmp/rsim 12000000 /tmp/dump.txt > /tmp/stretches.txt     # 12 million ticks, 1.2359e14 steps, about 10 minutes
    python3 py/stretches.py /tmp/stretches.txt /tmp/dump.txt

Prints (1) for every boundary word at the end of a stretch, what followed (period of the next stretch, length of
the break in ticks) and how often; (2) for every sixth stretch the number of cycles q, the number of 2-10-6 triples
in the region at its start, and the remainder q - triples/6 (q/1.2 - triples/6 for a 27-stretch).
"""
import collections
import re
import sys

ITEM = re.compile(r'^\(?([^)^]*)\)?(?:\^(\d+))?$')


def parse(items):
    for it in items:
        m = ITEM.match(it)
        yield m.group(1).split(','), int(m.group(2) or 1)


def tailword(items, n=6):
    out = []
    for pat, c in reversed(list(parse(items))):
        if pat == ['1'] and not out:
            continue
        for _ in range(min(c, n)):
            out[:0] = pat
        if len(out) >= n:
            break
    return ' '.join(out[-n:])


def triples(items):
    return sum(c for pat, c in parse(items) if sorted(pat) == ['10', '2', '6'])


ends, starts = {}, {}
for line in open(sys.argv[2]):
    f = line.split()
    if f[0] == 'E':
        ends[int(f[1])] = f[2:]
    elif f[0] == 'S':
        starts[int(f[1])] = f[2:]
S, cur = [], None
for line in open(sys.argv[1]):
    e = line.split()
    if e[0] == 'start':
        cur = (int(e[2]), int(e[4]))
    elif e[0] == 'end' and cur:
        S.append((cur[0], cur[1], int(e[2]) - cur[0], int(e[2])))
        cur = None
S = [s for s in S if s[2] >= 150 and s[0] > 20000]
table = collections.defaultdict(collections.Counter)
for a, b in zip(S, S[1:]):
    table[(a[1], tailword(ends[a[3] + 1]))][(b[1], b[0] - a[3])] += 1
print(f'{len(S)} stretches after tick 20,000')
for (per, word), nxt in sorted(table.items()):
    for (per2, gap), n in nxt.items():
        print(f'  {per}-stretch ends on "{word}": break of {gap} ticks, then a {per2}-stretch   ({n} times)')
print('length law:')
rows = []
for t, per, ln, _ in S:
    it = starts.get(t + 2 * per + 1)
    if it:
        q, tr = ln / per, triples(it)
        rows.append((t, per, q, tr, (q if per == 22 else q / 1.2) - tr / 6))
for r in rows[::6] + rows[-1:]:
    print('  tick %9d  period %d  cycles %8.1f  triples %6d  remainder %6.1f' % r)
