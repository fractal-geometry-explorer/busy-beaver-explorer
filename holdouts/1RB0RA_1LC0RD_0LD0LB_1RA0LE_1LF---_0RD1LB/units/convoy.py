"""Can the gap in front of a regular stretch stay open for ever?  Fed with the rhythm 0222, every unit of the stretch moves 6 cells left for
each 0222 (4 trips of the head), and also 6 cells for each 022222.  Call a rhythm even if it is made of the blocks 0222 and 022222 only.
Take any unit of the list, fed with any rhythm of a closed set (closedset.py), that hands on an even rhythm.  If it moves by dx cells while
it hands on b blocks, the gap between it and the stretch closes by dx + 6 b cells.  All cycles of unit, rhythm and place in the block are
searched at once: is this sum ever negative, where is it 0, and how large is it otherwise?
usage: python3 convoy.py R12_0.txt"""
import collections
import functools
import re
import sys

import numpy as np

from frontrows import PB, visit

NEXT = [{}, {2: 2}, {2: 3}, {2: 4}, {0: 1, 2: 5}, {2: 6}, {0: 1}]         # letters read in the block -> next letter


@functools.lru_cache(None)
def trip(cells, x, ph):
    """one arrival with absolute phase ph, first cell at x mod 4 -> cells, shift, phases handed on; None: does not fit"""
    idx = (ph + x - 1) % 4
    if PB[idx] == int(cells[0]): return None
    at = x; out = []; r = visit(cells, idx)
    while True:
        if r is None: return 'halt'
        if r[0] == 'R': out.append((r[3] - at) % 4)
        at += r[2]; cells = r[1]
        if r[0] == 'L' or not cells: return cells, at - x, tuple(out)
        r = visit(cells, None)


def main():
    R = [list(map(int, l.split())) for l in open(sys.argv[1]).read().split('\n')[1:] if l.strip()]
    units = ['111' + '01' * m + z for m in range(9) for z in ('00', '0000')] + ['00', '11', '0000']
    # a state: cells, position mod 4, state of the automaton, last phase in, last phase out, place in the block
    Q = [(u, 0, j, a, b, k) for u in units for j in range(len(R)) for a in range(4) for b in range(4) for k in range(1, 7)]
    ids = {s: i for i, s in enumerate(Q)}; E = []; i = 0
    while i < len(Q):
        cells, x, j, ph, last, k = Q[i]
        for l in range(4):
            if R[j][l] < 0: continue
            r = trip(cells, x, (ph + l) % 4)
            if r is None or r == 'halt' or not r[0]: continue
            b, kk, blocks = last, k, 0
            for q in r[2]:
                kk = NEXT[kk].get((q - b) % 4, 0); b = q; blocks += kk == 1
                if not kk: break
            if not kk: continue
            s = (r[0], (x + r[1]) % 4, R[j][l], (ph + l) % 4, b, kk)
            if s not in ids: ids[s] = len(Q); Q.append(s)
            E.append((i, ids[s], r[1] + 6 * blocks, l, len(r[2])))
        i += 1
    n = len(Q); A, B, W, _, O = map(np.array, zip(*E)); alive = np.ones(n, bool)
    while True:                                                    # only states on endless paths
        keep = alive[A] & alive[B]; a = np.zeros(n, bool); b = a.copy(); a[A[keep]] = True; b[B[keep]] = True
        if ((alive & a & b) == alive).all(): break
        alive &= a & b
    ei = np.nonzero(keep)[0]; A, B, W, O = A[keep], B[keep], W[keep], O[keep]
    print('states', n, ', on endless paths', alive.sum())

    def potential(w, use):
        d = np.zeros(n)
        for _ in range(2 * int(alive.sum()) + 5):
            nd = d.copy(); np.minimum.at(nd, B[use], d[A[use]] + w[use])
            if np.allclose(nd, d): return d
            d = nd
        return None
    d = potential(W, np.ones(len(A), bool)); print('cycle with a negative sum:', 'yes' if d is None else 'no')
    if d is None: return
    tight = np.nonzero(W + d[A] - d[B] == 0)[0]; nx = collections.defaultdict(list)
    for q in tight: nx[A[q]].append(q)

    def reach(s):
        seen = {s}; todo = [s]
        while todo:
            for q in nx[todo.pop()]:
                if B[q] not in seen: seen.add(B[q]); todo.append(B[q])
        return seen
    R2 = {s: reach(s) for s in set(A[tight])}; zero = [q for q in tight if A[q] in R2.get(B[q], ())]
    feed = collections.defaultdict(set)
    for q in zero: feed[A[q]].add((E[ei[q]][3], B[q]))
    words = {''.join(w) for w in _words(feed, 16)}; even = re.compile(r'2{0,5}((0222)|(022222))*(02{0,5})?')
    print('steps on cycles with sum 0:', len(zero), '; every rhythm fed there is even:', all(even.fullmatch(w) for w in words), '(%d words of length 16)' % len(words))
    use = np.ones(len(A), bool); use[zero] = False; lo, hi = 0.0, 3.0
    for _ in range(16):
        m = (lo + hi) / 2
        if potential(W - m * O, use) is None: hi = m
        else: lo = m
    print('all other cycles: the gap closes by at least %.3f cells per trip' % lo)


def _words(feed, n):
    S = {(s, ()) for s in feed}
    for _ in range(n): S = {(t, w + (str(l),)) for s, w in S for l, t in feed.get(s, ())}
    return {w for _, w in S}


if __name__ == '__main__': main()
