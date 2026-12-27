"""When does the next irregular block run out or come to the front?

    python3 py/odometer/frontlist.py /tmp/after.txt        (a list written by irregular.py)

A block is only affected by blocks to its left, so the blocks up to the irregular ones are a closed system: no new blocks are needed, and
only finitely many run-outs are possible.  Exact integers (lifetimes times a common power of 2), kept in a tree that finds the next run-out."""
import sys
from fractions import Fraction
from irregular import load


class Tree:
    """minimum of the run-out times; the map e -> 4e - 3t on everything right of a place"""
    def __init__(s, a):
        n = 1
        while n < len(a): n *= 2
        s.n, s.top = n, n.bit_length() - 1
        s.mn, s.k, s.b = [None] * n + a + [None] * (n - len(a)), [0] * (2 * n), [0] * (2 * n)
        for i in range(n - 1, 0, -1): s.up(i)

    def up(s, x):
        a, b = s.mn[2 * x], s.mn[2 * x + 1]
        s.mn[x] = b if a is None else a if b is None or a <= b else b

    def app(s, x, k, b):
        if s.mn[x] is None: return
        s.mn[x] = (s.mn[x] << (2 * k)) + b
        if x < s.n: s.b[x] = (s.b[x] << (2 * k)) + b; s.k[x] += k

    def push(s, x):
        if s.k[x]:
            s.app(2 * x, s.k[x], s.b[x]); s.app(2 * x + 1, s.k[x], s.b[x]); s.k[x] = s.b[x] = 0

    def first(s):
        x = 1
        while x < s.n:
            s.push(x); a, b = s.mn[2 * x], s.mn[2 * x + 1]
            x = 2 * x if b is None or (a is not None and a <= b) else 2 * x + 1
        return x - s.n

    def get(s, p):
        for i in range(s.top, 0, -1): s.push((s.n + p) >> i)
        return s.mn[s.n + p]

    def remove(s, p, t):
        s.get(p); x = s.n + p; s.mn[x] = None
        while x > 1:
            if x % 2 == 0: s.app(x + 1, 1, -3 * t)
            x //= 2; s.up(x)


def follow(head, rows, last, stop=None, passed=None):
    """('front', visit, facts), or ('middle', the last visit before the run-out, facts).
    With stop: ('stop', visit, (L, n1, the list as rows at that visit)).  With passed (a list): an irregular block that comes to the front is
    noted there as (o, its first length mod 4), and the run goes on; ('gone', visit, None) once no irregular block is left"""
    vis, L, n1, *_ = head; U = max(y.denominator for _, y, _ in rows)
    tree = Tree([int(y * U) for _, y, _ in rows]); r = [x[0] for x in rows] + [last]; o = [x[2] for x in rows]
    N = len(rows); nxt = list(range(1, N + 1)) + [None]; prv = [None] + list(range(N)); first = t = fronts = merges = second = 0; left = sum(x != 0 for x in o)

    def runouts(until):
        """run-outs between walls up to a time; the number of an irregular block if one is due"""
        nonlocal first, merges
        while tree.mn[1] is not None and tree.mn[1] <= until:
            j = tree.first(); n, p = nxt[j], prv[j]
            if o[j]: return j
            tree.remove(j, tree.mn[1]); r[n] += r[j]; prv[n] = p; merges += 1
            if p is None: first = n
            else: nxt[p] = n
        return None
    while True:
        zig = False; L0, n0, t0, vis0 = L, n1, t, vis
        if stop is not None and vis >= stop:
            out, j = [], first
            while j != N: out.append([r[j], Fraction(tree.get(j) - t, U), o[j]]); j = nxt[j]
            return 'stop', vis, (L, n1, out + [r[N]])
        if L == 1 and n1 > 20:                       # ordinary visits, 8 moves each
            q = (n1 - 8) // 4
            if stop is not None: q = min(q, stop - vis)
            n1 -= 4 * q; t += 8 * q * U; vis += q
        if vis == stop:
            assert runouts(t) is None
            continue
        if n1 == 0: t += 2 * U; zig = True; r[first] -= L != 2; L = 1 if L == 2 else 2
        else:
            n1 -= 1; t += 4 * U
            if L == 2: L = 0
            elif L == 1 and n1: L = 0; n1 -= 1
            elif L == 1: zig = True; r[first] -= 1; second += 1                               # run-out of the second kind
            elif n1: zig = True; L = 1; n1 -= 1
            else: zig = True; L = 2; r[first] -= 1
        if r[first] == 0:
            j = runouts(t - 1)
            if j is None:
                j = first; y = tree.get(j) - t; assert y % (2 * U) == 0
                n1 = 3 * (y // (2 * U)) + o[j]; fronts += 1; tree.remove(j, t); first = nxt[j]; prv[first] = None
                if o[j] and passed is not None:
                    passed.append((o[j], n1 % 4)); left -= 1
                    if not left and stop is None: return 'gone', vis, None
                elif o[j]: return 'front', vis + zig, dict(block=j, o=o[j], n1=n1, L=L, wall=r[first], fronts=fronts, merges=merges, second=second)
                j = runouts(t)
        else: j = runouts(t)
        if j is not None:
            if L0 == 1:                              # the jump above may have gone past it: state just before the visit where it is due
                q = max(0, min((tree.get(j) - t0 - 1) // (8 * U), (n0 - 4) // 4)); vis, n1, L = vis0 + q, n0 - 4 * q, 1
            return 'middle', vis, dict(block=j, o=o[j], n1=n1, L=L, walls=(r[j], r[nxt[j]]), fronts=fronts, merges=merges, second=second)
        vis += zig


if __name__ == '__main__':
    head, rows, last = load(sys.argv[1]); where, vis, x = follow(head, rows, last); n1 = x.pop('n1')
    big = lambda v: str(v) if v < 10 ** 15 else 'between 2^%d and 2^%d' % (v.bit_length() - 1, v.bit_length())
    print('irregular blocks', [(i, q[2]) for i, q in enumerate(rows) if q[2]], 'of', len(rows))
    print(where, 'at visit', big(vis), x, 'first block', big(n1), 'mod 4 =', n1 % 4)
