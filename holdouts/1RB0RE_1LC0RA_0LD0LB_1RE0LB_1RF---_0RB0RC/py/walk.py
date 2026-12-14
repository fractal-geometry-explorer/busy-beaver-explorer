"""The tail number of the macro map as a random walk, and the halting odds it gives (heuristic).

usage: python3 walk.py [EVENTS]        (default 60000 Q events, about 1 minute)

At each Q state the map continues (tail times 5/2) or pushes (tail halved), by the parity of a number the map keeps
mixing.  Counted along the run from blank tape (macro.py from its entry), the two are equally frequent and the
continue runs are geometric, as for fair coin flips.  A fair walk with steps +log(5/2) and -log 2 drifts upward and
falls by a factor F below its current value with probability about F^-theta, theta the root of
(5/2)^-theta / 2 + 2^theta / 2 = 1 (theta = 0.349).  Small tails halt (small_halts.py: 34 -> 14 -> 4 -> halt), so
the chance that the run ever halts after a point where the tail number is C is about (C/34)^-0.349.
"""
import collections
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from macro import Macro  # noqa: E402


def theta():
    lo, hi = 0.01, 2.0
    for _ in range(100):
        mid = (lo + hi) / 2
        if 0.5 * 2.5 ** -mid + 0.5 * 2 ** mid < 1:
            lo = mid
        else:
            hi = mid
    return lo


def main(argv):
    n = int(argv[0]) if argv else 60000
    m = Macro()
    nq = chain = run = maxrun = 0
    hist = collections.Counter()
    lowest_drop = 0
    peak = 0
    while nq < n:
        if m.kind == 'Q':
            nq += 1
            bits = m.C.bit_length()
            peak = max(peak, bits)
            lowest_drop = max(lowest_drop, peak - bits)
        r = m.step()
        if r == 'cont':
            chain += 1
            run = 0
        elif r == 'push':
            hist[chain] += 1
            chain = 0
            run += 1
            maxrun = max(maxrun, run)
    th = theta()
    C = m.C if m.kind == 'Q' else m.c
    print('%d Q events: %d pushes, %d continues; longest run of pushes %d; largest fall of the tail below its peak %d '
          'bits' % (nq, m.pushes, m.conts, maxrun, lowest_drop))
    print('continues before a push:', ' '.join('%d:%d' % kv for kv in sorted(hist.items())))
    print('tail number now has %d bits; theta = %.4f; chance of ever falling to 34: about 10^%.0f'
          % (C.bit_length(), th, -th * (C.bit_length() * math.log10(2) - math.log10(34))))


if __name__ == '__main__':
    main(sys.argv[1:])
