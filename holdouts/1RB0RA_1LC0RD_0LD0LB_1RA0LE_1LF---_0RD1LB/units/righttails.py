"""The right ends of the real run at the moments with a close group of three at the right end, as shapes for rightend.cpp.
Input: the TAILS file of `fastrows STEPS front TAILS` (count, then the last cells in the format of snap.c).  The right end
starts after the last stretch of CUT - 2 or more alternating cells, as in rightrun.py for CUT = 28.
usage: python3 righttails.py TAILS CUT SHAPES [MISSING]     (SHAPES: the CHECK file of rightend.cpp; MISSING: what it writes to stderr)"""
import sys, collections
def cells(t):
    s = ''
    for x in t:
        if x[0] in 'IO': s += ('1' if x[0] == 'I' else '0') * int(x[1:])
        elif s: s += ''.join(str((int(s[-1]) + 1 + i) % 2) for i in range(int(x)))
    return s
src, CUT, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
missing = {l.split()[1] for l in open(sys.argv[4]) if l.startswith('missing ')} if len(sys.argv) > 4 else None
W = collections.Counter()
for line in open(src):
    a = line.split(); n = int(a[0]); cur = []
    for x in a[1:]:
        if x[0] not in 'IO' and int(x) >= CUT - 2: cur = []
        else: cur.append(x)
    W[cells(tuple(cur)).rstrip('0') + '0'] += n
open(out, 'w').write('\n'.join(sorted(W)) + '\n')
print('moments', sum(W.values()), 'shapes', len(W), 'moments with shape <= 140:', sum(v for s, v in W.items() if len(s) <= 140))
if missing is not None: print('moments whose shape is at most 140 cells and not in the searched set:', sum(v for s, v in W.items() if len(s) <= 140 and s in missing))
