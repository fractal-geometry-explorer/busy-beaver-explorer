"""The top run of the chain at each overflow (README "The overflow resets the top run"; computed, not proved).

usage: python3 py/toprun.py preov_5.4e279.txt > py/transient/results/toprun_5.4e279.txt

Input: the tapes of py/preov.py, one per overflow, taken just before it (line: T step lo pos state e1 cells). For
each tape it prints the longest run of one 4-cell digit word that starts within 8 cells of the left end (the top
run, all digits 1 there, since the overflow carry is about to pass through it) and checks that its length k is at
least the overflow's number plus 11. lean/Reset.lean: after the overflow these k digits are k digits 0 that absorb
any number of calls below 2^k.
"""
import sys


def toprun(cells):
    best = (0, 0, '')
    for off in range(8):
        w = cells[off:off + 4]
        n = 0
        while cells[off + 4 * n:off + 4 * n + 4] == w:
            n += 1
        best = max(best, (n, off, w))
    return best


def main(path):
    ks = []
    other = 0
    for i, line in enumerate(open(path)):
        f = line.split()
        n, off, w = toprun(f[6])
        ones = w in ('1010', '0101')   # d0 one, or d1 / d2 one (the same word read one cell further)
        if ones:
            ks.append((i, n))
        else:
            other += 1
        print('%4d  lo %6s  tape %5d cells  top run %4d x %s (from cell %d)%s  k - i = %d'
              % (i, f[2], len(f[6]), n, w, off, '' if ones else '  NOT ONES', n - i))
    worst = min(k - i for i, k in ks)
    print('tapes: %d; top run all ones at %d, otherwise %d (the job\'s last tape, taken after its last overflow)'
          % (len(ks) + other, len(ks), other))
    print('at every all-ones top run: length k >= overflow number + %d; longest %d' % (worst, max(k for _, k in ks)))


if __name__ == '__main__':
    main(sys.argv[1])
