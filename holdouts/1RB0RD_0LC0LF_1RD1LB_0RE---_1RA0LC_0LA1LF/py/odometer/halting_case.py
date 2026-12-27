"""Which run-outs between two walls halt: the exact macro on short lists, one for every small case.

    python3 py/odometer/halting_case.py        about three minutes on 4 cores

An irregular block (R = 6 * 4^(i-1) * y + o, o = 1..5) at place 0 or 1 behind the first block runs out in the fourth visit, between walls of rl
and rr merged walls, in either phase and with several first blocks.  Every list is followed for 70 visits."""
from collections import defaultdict
from fractions import Fraction
from multiprocessing import Pool
from visits import Visits, tokens, macro


def case(a):
    P, o, rl, rr, phi, n1 = a
    walls = [2] * P + [rl, rr, 2, 2]; ys = [19200] * P + [32, 12800, 7680]      # lifetimes
    R = [int(y * Fraction(6 * 4 ** i, 4)) for i, y in enumerate(ys)]; R[P] += o
    c = 12 * 4 ** len(ys) - (0 if phi else 1)
    z, tapes = macro(tokens(Visits('10', n1, walls, [0] * len(walls), R, c, phi)), 70, 20)
    return a, z, len(tapes)


if __name__ == '__main__':
    jobs = [(P, o, rl, rr, phi, n1) for P in (0, 1) for o in (1, 2, 3, 4, 5) for rl in (1, 2, 3, 4) for rr in (1, 2, 3, 4, 5, 6) for phi in (0, 1)
            for n1 in ((600, 601, 602, 603) if P == 0 else (600, 602))]
    halts, count = defaultdict(list), defaultdict(int)
    with Pool(4) as pool:
        for (P, o, rl, *rest), z, n in pool.imap(case, jobs, chunksize=8):
            count[z] += 1
            if z == 'HALT': halts[P, o, rl, n].append(tuple(rest))
    print(dict(count))
    for (P, o, rl, n), l in sorted(halts.items()): print('place', P, 'R mod 6 =', o, 'left wall', rl, 'halts after', n, 'visits for (right wall, phase, first block)', l)
