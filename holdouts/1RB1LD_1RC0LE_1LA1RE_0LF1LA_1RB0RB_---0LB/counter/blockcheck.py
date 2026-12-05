"""Check that an era change does not depend on the length of the block of ones.

Takes a tape dumped by fastturn a few turns before an event (DUMPAT/DUMPFILE arguments), and runs the next turns
with the block at its dumped length n and at n+6, n+600 and n+6000 (same length mod 6). Prints for each whether
the machine halts (and where), or the block is absorbed into the counter (an era change), or nothing happens.

usage: python3 blockcheck.py DUMPFILE [TURNS]
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from engine import raw_turn, Halt


def load(fn):
    l = open(fn).read().split('\n')
    cells = []
    for r in l[0][1:].split(','):
        cells += [int(r[0])] * int(r[1:])
    p = int(l[1].split()[0])
    b = p - 1
    while cells[b] == 1:
        b -= 1
    return cells[:b + 1], p - 1 - b


def main():
    word, n0 = load(sys.argv[1])
    turns = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    left = next(i for i, c in enumerate(word) if c)
    for n in (n0, n0 + 6, n0 + 600, n0 + 6000):
        w, k, res = list(word), n, 'no event in %d turns' % turns
        for t in range(turns):
            try:
                w, s, k = raw_turn(w, k)
            except Halt as h:
                res = 'HALT in turn %d, step %d of the turn, %d cells left of the leftmost 1' % (
                    t + 1, h.args[0][0], left - (h.args[0][1] + len(w)))
                break
            except AssertionError:
                res = 'era change in turn %d: the block is absorbed' % (t + 1)
                break
        print('block %6d: %s' % (n, res))


if __name__ == '__main__':
    main()
