"""Compare the macro map with rsim (holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim.py) far out.

usage: python3 rsim_compare.py [E]        run rsim on this machine to 10^E steps (default 100; E = 280 takes about
                                          2 minutes), and compare its whole tape left of the active segment, cell run
                                          by cell run, with the frozen segments of the macro map.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', '..', '1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---', 'py'))
from macro import Macro  # noqa: E402
from rsim import RSim  # noqa: E402

M = '1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC'


def runs_push(out, bit, n):
    if out and out[-1][0] == bit:
        out[-1][1] += n
    else:
        out.append([bit, n])


def rsim_runs(items):
    """runs of the tape from rsim's items, up to the first long repeat of a word other than 1 (the tail)"""
    out = []
    for w, n in items:
        if w == '1':
            runs_push(out, 1, n)
            continue
        if n > 10 ** 4:
            break
        for _ in range(n):
            for ch in w:
                runs_push(out, int(ch), 1)
    return out


def macro_runs(F):
    out = []
    for fx, fy, fa, fb in F:
        for x, p in ((fx, fy), (fa, fb)):
            runs_push(out, 1, x + 1)
            runs_push(out, 0, 1)
            for _ in range(p):
                runs_push(out, 1, 1)
                runs_push(out, 0, 1)
            runs_push(out, 0, 1)
    return out


def main(argv):
    e = int(argv[0]) if argv else 100
    s = RSim(M)
    s.run(10 ** e)
    R = rsim_runs(s.items())
    m = Macro()
    while len(m.F) < 2 + sum(1 for b, n in R if b == 1 and n > 300):
        m.step()
    W = macro_runs(m.F)
    # the first frozen segment also holds the cells left of the start; compare from the second one
    j0 = [i for i, (b, n) in enumerate(W) if b == 1 and n > 300][1]
    i0 = next(i for i, (b, n) in enumerate(R) if b == 1 and n == W[j0][1])
    k = 0
    while i0 + k < len(R) and j0 + k < len(W) and R[i0 + k] == W[j0 + k]:
        k += 1
    nseg = sum(1 for b, n in R[i0:i0 + k] if b == 1 and n > 300)
    big = max(len(str(n)) for b, n in R[i0:i0 + k])
    print('rsim at %.3g steps: %d of the %d runs right of the first segment equal the macro map (%d frozen segments, '
          'counts up to %d digits); the rest is the active segment and tail' % (s.steps, k, len(R) - i0, nseg, big))


if __name__ == '__main__':
    main(sys.argv[1:])
