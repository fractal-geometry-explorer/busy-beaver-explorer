"""Find the extra cell `1` in a left tape that does not parse as a chain (README "The counting engine").

usage: python3 py/extra_one.py SNAPFILE   (lines `S t lo head state 0 cells`, head in C on the engine, as written by
       c/settle.c-style runs; the tape left of the engine's cell 1 is parsed)

Parses the left part from the engine outwards with the WF grammar of Chain.lean (state = the protocol the next
region answers: 0 -> d0 digits or M, 1 -> d1 digits or X1, 2 -> d2 digits, X2 or P).  Where the parse stops,
it tries to skip one cell `1` and go on in the same protocol, and prints the place, the cells around it (nearest
the engine first) and how far the parse then gets."""
import collections
import sys

WORDS = {'d0': ['1000', '1010'], 'm': ['0110'], 'd1': ['0100', '0101'], 'x1': ['1'], 'd2': ['0001', '0101'],
         'x2': ['101'], 'p': ['1101']}
G = {0: [('d0', 0), ('m', 1)], 1: [('d1', 1), ('x1', 2)], 2: [('d2', 2), ('x2', 2), ('p', 0)]}


def reach_from(s, i0, st0):
    """s: the left part, left to right, head at its right end; consumed cells -> reachable protocol states"""
    n = len(s)
    R = collections.defaultdict(set)
    R[i0].add(st0)
    best = i0
    for i in range(i0, n + 1):
        if i not in R:
            continue
        best = i
        for st in list(R[i]):
            for kind, nx in G[st]:
                for w in WORDS[kind]:
                    L = len(w)
                    if i + L <= n and s[n - i - L:n - i] == w:
                        R[i + L].add(nx)
    return R, best


def main(path):
    for line in open(path):
        x = line.split()
        lo, B, tp = int(x[2]), int(x[3]), x[6]
        left = tp[:B - lo - 1]
        n = len(left)
        R, best = reach_from(left, 0, 0)
        if best >= n - 4:
            print('t=%s: parses (%d cells left over at the left end)' % (x[1][:8], n - best))
            continue
        hit = None
        for i in sorted(R, reverse=True):
            for st in sorted(R[i]):
                if left[n - i - 1] == '1':
                    R2, b2 = reach_from(left, i + 1, st)
                    if b2 >= n - 4:
                        hit = (i, st, b2)
                        break
            if hit:
                break
        if not hit:
            print('t=%s: stops %d cells from the engine; no single extra 1 explains it' % (x[1][:8], best))
            continue
        i, st, b2 = hit
        nf = left[::-1]
        print('t=%s: extra 1 at %d cells from the engine, protocol %d: ...%s [1] %s...; then parses to the left end'
              % (x[1][:8], i, st, nf[i - 12:i], nf[i + 1:i + 13]))


if __name__ == '__main__':
    main(sys.argv[1])
