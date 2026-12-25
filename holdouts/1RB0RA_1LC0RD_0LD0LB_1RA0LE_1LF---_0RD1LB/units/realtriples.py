#!/usr/bin/env python3
"""Which close groups of three units in the real run could halt, if the head brought them the right rhythm?

Reads the groups of 'fastrows STEPS groups' and the table of threes.cpp (least number of trips from the left until a
halt, for every form of three units).  Lengths are exact below 16 cells from cut to cut, as in the table.

usage: /tmp/threes 3 12 0 any /tmp/dist.txt; /tmp/fastrows 1e14 groups > /tmp/groups.txt
       python3 realtriples.py /tmp/dist.txt /tmp/groups.txt
"""
import re
import sys

least = {}
for line in open(sys.argv[1]):
    a = list(map(int, line.split()))
    least[tuple(a[1:])] = a[0]


def nrm(c): return c if c < 16 else 12 + c % 4


def cuts(group):
    d = []
    for i, x in enumerate(group.split()):
        if i % 2: d.append(nrm(int(x) + 2))       # free cells + the two cells at the cuts
        else: d += [1, nrm(2 * int(x[:-1]) + 2)] + ([1, 1] if x[-1] == 'v' else [])
    return tuple(d)


kinds = moments = can = canm = 0
best = None
for line in open(sys.argv[2]):
    m = re.match(r'(\d+) (\d+[uv] \d+ \d+[uv] \d+ \d+[uv])$', line.strip())
    if not m: continue
    n, g = int(m.group(1)), m.group(2)
    kinds += 1
    moments += n
    d = least.get((0,) + cuts(g))
    if d is not None:
        can += 1
        canm += n
        if best is None or d < best[0]: best = (d, g, n)
print('groups of exactly three close units: %d kinds, %d moments; %d kinds (%d moments) can halt for some rhythm'
      % (kinds, moments, can, canm))
if best: print('the soonest: %s (seen %d times) after %d trips from the left' % (best[1], best[2], best[0]))
