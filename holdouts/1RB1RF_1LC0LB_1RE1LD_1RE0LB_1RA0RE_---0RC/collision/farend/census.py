"""Classify the far end before each arrival (output of farc) and count the transitions between shapes.
Usage: (for s in $(seq 101 140); do echo SEED; ./farc $s 1000 30000 90000; done) | python3 census.py
Shapes (t = block digit 0011/0001/0111, z = zero word 0110, b = nonzero Block word, E2 = a second end counter and row):
  1011 t+ z          the far counter
  1011 t+ z t z      with a hole
  1011 t+ 1011 U     the up-counter (U Block-coded, gains 6 per overflow)
  1011 t z 1101 1011 z [E2]   the x4 gadget (absorbing)"""
import sys, re
from collections import Counter
C = {'0011': 't', '0001': 't', '0111': 't', '0110': 'z', '0010': 'b', '1110': 'b', '0000': 'h', '1001': 'r', '1000': 'R'}
def cls(l):
    out = []
    for t in l.split()[1:]:
        s = C.get(t.split('^')[0], t.split('^')[0])
        if out and out[-1].rstrip('+') == s: out[-1] = s + '+'
        else: out.append(s)
    k = ' '.join(out)
    k = re.sub(r'((1100|1101|0100|0101)\+? ?)+r R', 'E2', k)
    if '1011 z b' in k: k = re.sub(r'1011 z (b\+? z ?)+.*', '1011 U', k)
    return k
tr = Counter(); seen = Counter(); prev = None; bad = 0
for l in sys.stdin:
    if l.startswith('SEED'): prev = None; continue
    if l.startswith('BAD'): bad += 1; print(l.strip()); continue
    if not l.startswith('A '): continue
    c = cls(l); seen[c] += 1
    if prev is not None: tr[(prev, c)] += 1
    prev = c
for k, v in seen.most_common(): print(v, k)
print()
for (a, b), v in sorted(tr.items()): print('%6d  %-35s -> %s' % (v, a, b))
print('BAD', bad)
