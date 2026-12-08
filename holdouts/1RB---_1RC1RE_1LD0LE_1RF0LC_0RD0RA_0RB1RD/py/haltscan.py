"""Look for a halting event: every stack with level 1 = (0, M) or (2, M) (M = 30) and up to DEPTH levels above it,
each with 0 or 2..8 ones and 0..8 units, run on the plain machine to the next moment the head is in state C at the
right end of the tape.

  python3 py/haltscan.py DEPTH
"""
import itertools
import sys

from stackmap import plain_next, phi

LV = [(n, m) for n in (0, 2, 3, 4, 5, 6, 7, 8) for m in range(9)]


def main(depth):
    tot = halts = maxed = covered = 0
    for d in range(depth + 1):
        for up in itertools.product(LV, repeat=d):
            for n1 in (0, 2):
                s = [(n1, 30)] + list(up)
                st, out = plain_next(s, maxsteps=10 ** 6)
                tot += 1
                if out == 'HALT':
                    halts += 1
                    print("HALT", s, st, flush=True)
                elif out == 'MAX':
                    maxed += 1
                    print("MAX", s, flush=True)
                if phi(s) is not None:
                    covered += 1
    print(f"depth <= {depth}: {tot} stacks, {covered} covered by phi, {halts} halt, {maxed} not back within 10^6 steps")


if __name__ == "__main__":
    main(int(sys.argv[1]))
