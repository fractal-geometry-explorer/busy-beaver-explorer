"""The test of automaton_prices.py on the moves that the run from blank tape really makes, and on no others.

    g++ -O2 -march=native -o real_moves c/real_moves.cpp && ./real_moves 9 1e9 moves.txt [parity] && python3 py/real_prices.py moves.txt

Any set of tapes that contains the real run allows at least these moves.  So if no prices exist here, then no such set helps, however
narrow it is, as long as the price of a cell and the number of a situation depend only on K cells (and on the parities, if recorded).
The failure is again checked in whole numbers.  Needs numpy and scipy."""
import sys
from collections import Counter, defaultdict, deque
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
from automaton_prices import T, wall, exact


def load(name):
    """List of (from, to, {cell kind: change of its number}, growth of the block)."""
    rows = [l.split() for l in open(name)]
    K, tails = int(rows[0][1]), [r[1] for r in rows if r[0] == 'T']
    m = (1 << K) - 1
    tag = lambda t, near, c: t ^ (1 if c else 2 if near else 0)
    parity = any(int(r[1]) // 6 >> 2 * K + 7 & 15 for r in rows if r[0] == 'M')
    if not parity: tag = lambda t, near, c: 0
    # left: (cells, parities); right: ('b', bottom) next to the block, else (number of cells up to K, cells, bottom, parities)
    def pushL(l, w): return (l[0] << 1 | w) & m, tag(l[1], l[0] & 1, w)
    def pushR(r, w):
        if r[0] == 'b': return 1, w, r[1], tag(0, 0, w)
        return min(K, r[0] + 1), (r[1] << 1 | w) & m, r[2], tag(r[3], r[1] & 1, w)
    out = []
    for kind, *a in rows:
        cells = Counter()
        if kind == 'M':
            k, q = divmod(int(a[0]), 6)
            f = []
            for bits in (1, 1, K, K, 5, 2, 2): f.append(k & (1 << bits) - 1); k >>= bits
            right, c, A, B, room, gl, gr = f
            l, r, q = (A, gl), (room, B, k, gr) if room else ('b', k), 'ABCDEF'[q]
            w, d, q2 = T[q][c]
            if right: x = q, 'R', l, pushR(r, c); cells['R', r, c] -= 1
            else: x = q, 'L', pushL(l, c), r; cells['L', l, c] -= 1
            if d == 1: y = q2, 'R', pushL(l, w), r; cells['L', l, w] += 1
            else: y = q2, 'L', l, pushR(r, w); cells['R', r, w] += 1
            del cells['L', (0, 0), 0]                            # blank tape at the left end costs nothing
            out.append((x, y, cells, 0))
        elif kind == 'W':
            q, A, bot = map(int, a)
            l, q = (A & m, A >> K), 'ABCDEF'[q]
            q2, left, p, tail, grow = wall(q, bot & 1, tails[bot >> 1])
            r = 'b', tails.index(tail) * 2 + p
            for c in reversed(left): cells['R', r, c] += 1; r = pushR(r, c)
            out.append(((q, 'R', l, ('b', bot)), (q2, 'L', l, r), cells, grow))
    return out


def joined(M):
    """The same question with fewer situations: a situation with few moves in and out is replaced by the pairs of moves through it.
    Entries (from, to, cells, growth, number of moves)."""
    E, into, out, n = {}, defaultdict(set), defaultdict(set), 0
    def add(x, y, cells, grow, steps):
        nonlocal n
        E[n] = x, y, {k: v for k, v in cells.items() if v}, grow, steps
        out[x].add(n); into[y].add(n); n += 1
    for m in M: add(*m, 1)
    queue = deque(set(out) | set(into))
    while queue:
        y = queue.popleft()
        I, O = into[y], out[y]
        if I & O or len(I) * len(O) > len(I) + len(O): continue
        new = [(E[i], E[o]) for i in I for o in O]
        for i in I | O:
            x, z = E.pop(i)[:2]
            out[x].discard(i); into[z].discard(i); queue.extend({x, z} - {y})
        for a, b in new:
            cells = Counter(a[2])
            for k, v in b[2].items(): cells[k] += v
            add(a[0], b[1], cells, a[3] + b[3], a[4] + b[4])
    best = {}
    for x, y, cells, grow, steps in E.values():
        k = x, y, tuple(sorted(cells.items(), key=repr))
        if k not in best or grow < best[k][0]: best[k] = grow, steps
    return [k + v for k, v in best.items()]


def solve(E):
    """As in automaton_prices.py, with the number of moves of each entry."""
    ix, R, C, V = {}, [], [], []
    for i, (x, y, cells, _, steps) in enumerate(E):
        for key, v in [(('at', y), 1), (('at', x), -1)] * (x != y) + [(('price', k), v) for k, v in cells] + [('eps', -steps)]:
            R.append(i); C.append(ix.setdefault(key, len(ix))); V.append(v)
    free = [(None, None) if k[0] == 'at' else (0, None) for k in ix]
    res = linprog(np.eye(1, len(ix), ix['eps'])[0], A_ub=sp.csr_matrix((V, (R, C)), shape=(len(E), len(ix))), b_ub=[e[3] for e in E],
                  bounds=free, method='highs-ipm')
    return res.fun, -res.ineqlin.marginals


if __name__ == '__main__':
    M = load(sys.argv[1])
    E = joined(M)
    print(len(M), 'moves, joined to', len(E), flush=True)
    eps, y = solve(E)
    if eps < 1e-9: print('PRICES EXIST for the recorded moves')
    else: print('no prices; moves per lost cell %.3f; exact (entries, cells lost):' % (1 / eps), exact([e[:4] for e in E], y))
