"""Can prices given by finite automata pay for every cell that the block at the right end loses?

One automaton reads the tape left of the head from its far end, the other the tape right of the head from the block.  Every cell has a price
of 0 or more that depends on its automaton state and its symbol; a further number g depends on the head's state and both automaton states.
If the total never rises by more than the block grows, for every move, then the price is a bound on the loss per cell of tape.
Here a state is the longest suffix of the last cells read that lies in a finite set of words (all words of K cells, or a set that grows).
Moves off the blank left end are left out, which only makes the task easier.

    python3 py/automaton_prices.py window K       one test, K cells on both sides
    python3 py/automaton_prices.py refine SEC     start from 3 cells and split the states that the failure uses, for SEC seconds

If no prices exist, the program prints a combination of moves with whole-number multiplicities that uses up no kind of cell, returns to
where it started and still takes cells from the block.  It is checked in exact arithmetic, so that verdict does not depend on the solver.
Needs numpy and scipy."""
import sys, time, itertools
from collections import Counter, defaultdict, deque
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog

T = {'A': [(1, 1, 'B'), (0, 1, 'D')], 'B': [(0, -1, 'C'), (1, -1, 'D')], 'C': [(1, 1, 'A'), (1, -1, 'A')],
     'D': [(1, 1, 'E'), (1, -1, 'B')], 'E': [None, (0, 1, 'F')], 'F': [(1, 1, 'A'), (1, 1, 'F')]}


def wall(q, p, tail):
    """The head enters a long block (length of parity p, then tail) in state q; the situation when it leaves to the left:
    state, cells left behind before the block, new parity, new tail, growth of the block."""
    N, base = 60 + p, 20
    t = [0] * base + [1] * N + [int(c) for c in tail] + [0] * 40
    h, mid = base, base + 30
    while h >= base:
        w, d, q = T[q][t[h]]
        t[h] = w
        h += d
    s = e = mid
    while s > base and t[s - 1]: s -= 1
    while t[e]: e += 1
    return q, t[base:s], (e - s) % 2, ''.join(map(str, t[e:])).rstrip('0'), e - s - N


def automaton(C):
    """States: words of C (closed under dropping a cell at either end); reading c goes to the longest suffix in C."""
    memo = {}
    def d(s, c):
        if (s, c) not in memo:
            w = s + str(c)
            while w not in C: w = w[1:]
            memo[s, c] = w
        return memo[s, c]
    z = ''
    for _ in range(60): z = d(z, 0)
    return d, z


def moves(CL, CR):
    """All moves (from, to, {cell kind: change of its number}, growth) between situations (state, side, left, right); the cell read is
    the top of the tape on that side.  Reached from the end of a visit with any left part without 00."""
    dl, l0 = automaton(CL)
    dr0, z = automaton(CR)
    dr = lambda s, c: ('i', s[1], dr0(s[2] if s[0] == 'i' else z, c))
    into = {'L': defaultdict(set), 'R': defaultdict(set)}      # state -> (state before, cell) seen on the tape
    wait = {'L': defaultdict(set), 'R': defaultdict(set)}      # state -> situations that read there
    nodes, out, queue = {}, set(), deque()

    def node(x):
        if x not in nodes: nodes[x] = len(nodes); queue.append(x)

    def push(side, s, c):
        y = (dl if side == 'L' else dr)(s, c)
        if (s, c) not in into[side][y]:
            into[side][y].add((s, c))
            for x in list(wait[side][y]): read(x, s, c)
        return y

    def emit(x, y, cells, grow):
        out.add((x, y, tuple(sorted((k, v) for k, v in cells.items() if v)), grow))
        node(y)

    def read(x, s, c):
        q, side, l, r = x
        if side == 'L' and s == l0 and c == 0: return           # may be the blank left end
        if T[q][c] is None: raise SystemExit('a halt is reached: this pair of automata is too coarse')
        w, d, q2 = T[q][c]
        if side == 'L': l = s
        else: r = s
        cells = Counter({(side,) + (s, c): -1})
        if d == 1: cells['L', l, w] += 1; y = (q2, 'R', push('L', l, w), r)
        else: cells['R', r, w] += 1; y = (q2, 'L', l, push('R', r, w))
        emit(x, y, cells, 0)

    todo, seen = [(l0, 0)], {(l0, 0)}
    while todo:
        s, last = todo.pop()
        for c in ((0, 1) if last else (1,)):
            y = (push('L', s, c), c)
            if y not in seen: seen.add(y); todo.append(y)
    for l, last in seen:
        if last == 0:
            for p in (0, 1): node(('F', 'R', push('L', push('L', l, 1), 0), ('b', (p, '0101111'))))
    while queue:
        x = queue.popleft()
        q, side, l, r = x
        top = l if side == 'L' else r
        if side == 'R' and r[0] == 'b':
            q2, cells, p, tail, grow = wall(q, *r[1])
            b, num = ('b', (p, tail)), Counter()
            for c in reversed(cells): num['R', b, c] += 1; b = push('R', b, c)
            emit(x, (q2, 'L', l, b), num, grow)
        else:
            wait[side][top].add(x)
            for s, c in list(into[side][top]): read(x, s, c)
    return nodes, sorted(out, key=repr)


def solve(nodes, M):
    """Least eps such that prices exist if every move may raise the total by eps; the multiplicities of the moves that force it."""
    kinds, R, C, V, n = {}, [], [], [], len(nodes)
    for i, (x, y, cells, _) in enumerate(M):
        for j, v in [(nodes[y], 1), (nodes[x], -1)] + [(n + 1 + kinds.setdefault(k, len(kinds)), v) for k, v in cells] + [(n, -1)]:
            R.append(i); C.append(j); V.append(v)
    nv = n + 1 + len(kinds)
    res = linprog(np.eye(1, nv, n)[0], A_ub=sp.csr_matrix((V, (R, C)), shape=(len(M), nv)), b_ub=[m[3] for m in M],
                  bounds=[(None, None)] * n + [(0, None)] * (nv - n), method='highs')
    return res.fun, -res.ineqlin.marginals


def exact(M, y):
    """Whole-number multiplicities near a multiple of y that prove that no prices exist: (moves, cells lost), or None."""
    y = np.where(y > 1e-10, y, 0) / y[y > 1e-10].min()
    for d in range(1, 5000):
        k = np.rint(y * d)
        if abs(y * d - k).max() > 0.02: continue
        flow, use, lost = Counter(), Counter(), 0
        for i in np.nonzero(k)[0]:
            a, (x, z, cells, grow) = int(k[i]), M[i]
            flow[x] -= a; flow[z] += a; lost -= a * grow
            for c, v in cells: use[c] += a * v
        if lost > 0 and not any(flow.values()) and min(use.values()) >= 0: return int(k.sum()), lost
    return None


def closed(C):
    C, todo = set(C), list(C)
    while todo:
        w = todo.pop()
        for v in (w[1:], w[:-1]):
            if v not in C: C.add(v); todo.append(v)
    return C


def words(K): return {''.join(p) for n in range(K + 1) for p in itertools.product('01', repeat=n)}


def test(CL, CR):
    nodes, M = moves(CL, CR)
    eps, y = solve(nodes, M)
    print('words', len(CL), len(CR), 'longest', max(map(len, CL)), max(map(len, CR)), 'situations', len(nodes), 'moves', len(M), end=' ')
    if eps < 1e-9: print('PRICES EXIST', flush=True); return None
    print('no prices; moves per lost cell %.3f; exact (moves, cells lost):' % (1 / eps), exact(M, y), flush=True)
    return M, y


def refine(sec):
    CL = CR = words(3)
    t0 = time.time()
    while time.time() - t0 < sec:
        r = test(CL, CR)
        if r is None: return
        use = Counter(), Counter()
        for (x, *_), v in zip(*r):
            if v > 1e-9:
                use[0][x[2]] += v
                if x[3][0] == 'i': use[1][x[3][2]] += v
        CL, CR = (closed(C | {b + w for w, _ in U.most_common(max(3, len(U) // 4)) for b in '01'}) for C, U in zip((CL, CR), use))


if __name__ == '__main__':
    n = int(sys.argv[2])
    if sys.argv[1] == 'window': test(words(n), words(n))
    else: refine(n)
