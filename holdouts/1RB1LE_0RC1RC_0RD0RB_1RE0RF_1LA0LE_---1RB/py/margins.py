"""How close the run comes to the halting shape, measured at the jumps of msim.py.

A halt needs a countdown to meet a block of ones cut down to `1 0 1` (see README, "Where it can halt"). The
block is used by the ones jump, 2 ones per round. This logs every gap jump and ones jump of the accelerated run:

  - a leaf that finishes its countdown inside a block (ones jump with k = A): the ones left, n - 2A, and the
    fraction of the block left;
  - a block that runs out before the leaf is done (k < A): the ones left and the rounds still owed;
  - a gap that runs out before the leaf is done: the zeros left when the jump stops (6, 8 or 10), and whether the
    leaf then eats the block that follows (the next jump is a ones jump of the same leaf).

Usage:  python3 margins.py STEPS        (1e19 takes about 35 s)
"""
import sys, math
from collections import Counter
import msim

def main(maxsteps):
    gapend = Counter(); fin = []; out = []; eat = Counter(); last = [None]
    def log(kind, steps, A, b, n, k):
        if k < 1: return                      # no jump made
        if last[0] is not None:               # the jump after a gap end
            owed, left = last[0]
            eat[(left, kind == 'ones' and owed - 3 <= A <= owed)] += 1
            last[0] = None
        if kind == 'gap':
            if k < A: gapend[n - 6*k] += 1; last[0] = (A - k, n - 6*k)
        elif k == A: fin.append((steps, A, n, n - 2*A))
        else: out.append((steps, A, n, n - 2*k, A - k))
    msim.LOG = log
    s = msim.Sim(); msim.run(s, until_steps=maxsteps)
    msim.LOG = None
    print('run to step %d' % s.steps)
    print('gap ends before the leaf is done, zeros left when the jump stops:', dict(sorted(gapend.items())))
    print('the jump right after a gap end is a ones jump of the same leaf (left, eats): ', dict(sorted(eat.items())))
    print('blocks that run out before the leaf is done: %d' % len(out))
    for st, A, n, left, owed in out: print('   step %d  A=%d  block %d  ones left %d  rounds owed %d' % (st, A, n, left, owed))
    print('leaves that finish inside a block: %d' % len(fin))
    lo = min(fin, key=lambda t: t[3]); fr = min(fin, key=lambda t: t[3]/t[2])
    print('   fewest ones left: %d (block %d, step %d)' % (lo[3], lo[2], lo[0]))
    print('   smallest fraction left: %.4f (%d of %d, step %d)' % (fr[3]/fr[2], fr[3], fr[2], fr[0]))
    late = [t for t in fin if t[0] > 1e12]
    if late:
        lo = min(late, key=lambda t: t[3]); fr = min(late, key=lambda t: t[3]/t[2])
        print('   after step 10^12: %d leaves, fewest ones left %d, smallest fraction %.4f' % (len(late), lo[3], fr[3]/fr[2]))

if __name__ == '__main__':
    main(float(sys.argv[1]) if len(sys.argv) > 1 else 1e15)
