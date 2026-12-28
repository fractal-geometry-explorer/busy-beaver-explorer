"""1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: the tables of lean/Streams.lean.

The closure of group_streams.py, redone for the group rule of lean/Groups.lean exactly: groups are removed when they
vanish (so the histories on the two sides of a boundary can differ: pairs tB), the first group reads the r of the
long unit and its vanishing hands the r to the next one, and the left end is Groups.lean's `lend`.  Seeds come from
rounds 10 to 400 after groupStart.  Prints the closed tables (as in Streams.lean), the failing cases (only an r at the
left end), and histories for the state 100 rounds after groupStart (startK).

    python3 stream_tables.py            prints sizes and failing cases
    python3 stream_tables.py --lean     prints the tables in Lean syntax
"""
import sys, threading
from collections import Counter

LEND = {('a', 'a0'): ([], 'a1'), ('a', 'a1'): ([(0, 2)], 'a0'), ('a', 'a4'): ([(3, 1)], 'a0'), ('a', 'b0'): ([], 'a4'),
        ('a', 'b4'): ([(3, 0)], 'a0'), ('b', 'a0'): ([], 'b4'), ('b', 'a1'): ([(0, 1)], 'b0'), ('b', 'a4'): ([(3, 0)], 'b0')}
GROUP_START = (12, [(1, 0, True), (2, 1, False), (2, 0, False), (1, 1, False), (3, 0, True), (2, 1, False), (3, 0, False),
                    (3, 0, False)], 'a4')
H, K = 3, 4


class Stuck(Exception):
    pass


def push(h, c):
    return (h + c)[-H:]


class Node:
    def __init__(s, b, d, h):
        s.b, s.d, s.h, s.hin, s.hout, s.left, s.right = b, d, h, '^^^', '^^^', None, None


class State:
    """Groups.lean's Send and First as linked groups, with the last letters into and out of each group."""
    def __init__(s, x, groups, l):
        s.x, s.l, s.first, s.last, s.endh, s.words = x, l, None, None, '^^^', set()
        for b, d, h in groups:
            s.append(Node(b, d, h))

    def append(s, n):
        if s.last:
            s.last.left, n.right = n, s.last
        else:
            s.first = n
        s.last = n

    def remove(s, g):
        if g.right:
            g.right.left = g.left
        else:
            s.first = g.left
        if g.left:
            g.left.right = g.right
        else:
            s.last = g.right

    def emit(s, g, z):
        s.words.add(g.hout + z)
        g.hout = push(g.hout, z)
        return s.send(g.left, z)

    def send(s, g, z):
        if g is None:
            s.words.add(s.endh + z)
            s.endh = push(s.endh, z)
            r = LEND.get((z, s.l))
            if r is None:
                raise Stuck('r at the left end' if z == 'r' else 'b b at the left end')
            n, s.l = r
            for b, d in n:
                g2 = Node(b, d, False)
                g2.hin = g2.hout = s.endh
                s.append(g2)
            return 0
        g.hin = push(g.hin, z)
        if not g.h:
            if z == 'b':
                s.emit(g, 'b')
                return 0
            g.h = z == 'r'
            g.d += s.emit(g, 'a')
            return 0
        if z == 'b':
            g.h = False
            s.emit(g, 'r')
            return 0
        if z == 'r':
            raise Stuck('r r')
        if g.b > 0:
            g.b -= 1
            g.h = False
            s.emit(g, 'b')
            s.emit(g, 'r')
            return 0
        if g.left is None:
            raise Stuck('the last group vanishes')
        s.emit(g, 'b')
        left = g.left
        s.remove(g)
        s.words.add(g.hout + 'a')
        g.hout = push(g.hout, 'a')
        return g.d + s.send(left, 'a')

    def round(s):
        s.x -= 1
        while True:
            g = s.first
            g.hin = push(g.hin, 'r')
            if not g.h:
                g.h = True
                g.d += s.emit(g, 'a')
                return
            if g.b > 0:
                g.b -= 1
                s.emit(g, 'b')
                s.emit(g, 'r')
                return
            s.emit(g, 'b')
            s.remove(g)
            s.x += 3 * g.d

    def nodes(s):
        out, g = [], s.first
        while g:
            out.append(g)
            g = g.left
        return out


def seeds(rounds, start):
    s = State(*GROUP_START)
    R, B, E = set(), set(), set()
    for k in range(rounds):
        s.round()
        if k < start:
            s.words = set()
            continue
        prev = 'rrr'
        for i, g in enumerate(s.nodes()):
            R.add((g.hin, (g.b, g.h), g.hout, i == 0))
            B.add((prev, g.hin))
            prev = g.hout
        B.add((prev, s.endh))
        E.add((s.endh, s.l))
    W = {w for w in s.words if '^' not in w}
    return W, R, B, E


def step(g, z, first):
    b, h = g
    if first:
        if not h:
            return (b, True), 'a'
        return ((b - 1, True), 'br') if b > 0 else ('gone', 'b')
    if not h:
        return ((b, True), 'a') if z == 'r' else (g, z)
    if z == 'b':
        return (b, False), 'r'
    if z == 'r':
        raise Stuck('r r')
    return ((b - 1, False), 'br') if b > 0 else ('gone', 'ba')


def pushw(h, o):
    out = []
    for c in o:
        out.append(h + c)
        h = push(h, c)
    return out, h


def close(W, R, B, E):
    fails, V = Counter(), set()
    while True:
        size = len(W), len(R), len(B), len(E), len(V)
        for hin, g, hout, first in list(R):
            for z in ('r' if first else 'abr'):
                if not first and hin + z not in W:
                    continue
                try:
                    g2, o = step(g, z, first)
                except Stuck as e:
                    fails[str(e)] += 1
                    continue
                ws, hout2 = pushw(hout, o)
                W.update(ws)
                if g2 == 'gone':
                    V.add((push(hin, z), hout2, first))
                else:
                    R.add((push(hin, z), g2, hout2, first))
        for p, q in list(B):
            for z in 'abr':
                if p + z in W:
                    if q + z not in W:
                        fails['a pair that does not carry a word over'] += 1
                    B.add((push(p, z), push(q, z)))
        for p, h1 in list(B):
            for v1, v2, _ in list(V):
                if v1 == h1:
                    for q1, q in list(B):
                        if q1 == v2:
                            B.add((p, q))
        for v1, v2, f in list(V):
            if f:
                for hin, g, hout, first in list(R):
                    if not first and (v2, hin) in B:
                        R.add((hin, g, hout, True))
        for h, l in list(E):
            for z in 'abr':
                if h + z not in W:
                    continue
                r = LEND.get((z, l))
                if r is None:
                    fails['r at the left end' if z == 'r' else 'b b at the left end'] += 1
                    continue
                n, l2 = r
                h2 = push(h, z)
                E.add((h2, l2))
                for b, d in n:
                    R.add((h2, (b, False), h2, False))
                    B.add((h2, h2))
        if (len(W), len(R), len(B), len(E), len(V)) == size:
            return fails, V


def fit(R, B, E, gs, l):
    cur = {hout: [(hin, hout)] for hin, g, hout, f in R if f and g == (gs[0][0], gs[0][2])}
    for b, d, h in gs[1:]:
        nxt = {}
        for ho, path in cur.items():
            for hin, g, hout, f in R:
                if not f and g == (b, h) and (ho, hin) in B and hout not in nxt:
                    nxt[hout] = path + [(hin, hout)]
        cur = nxt
    for ho, path in cur.items():
        for eh, ll in E:
            if ll == l and (ho, eh) in B:
                return path, eh


def main():
    W, R, B, E = seeds(400, 10)
    fails, V = close(W, R, B, E)
    s = State(*GROUP_START)
    for _ in range(100):
        s.round()
    gs = [(g.b, g.d, g.h) for g in s.nodes()]
    if '--lean' in sys.argv:
        L = lambda c: '.' + c
        hi = lambda h: '(%s, %s, %s)' % tuple(L(c) for c in h)
        tf = lambda b: 'true' if b else 'false'
        print('def tW : List (Hi × GL) := [%s]' % ', '.join('(%s, %s)' % (hi(w[:3]), L(w[3])) for w in sorted(W)))
        print('def tR : List (Hi × (Nat × Bool) × Hi × Bool) := [%s]' % ', '.join(
            '(%s, (%d, %s), %s, %s)' % (hi(a), g[0], tf(g[1]), hi(c), tf(f)) for a, g, c, f in sorted(R)))
        print('def tB : List (Hi × Hi) := [%s]' % ', '.join('(%s, %s)' % (hi(p), hi(q)) for p, q in sorted(B)))
        print('def tE : List (Hi × LE) := [%s]' % ', '.join('(%s, .%s)' % (hi(h), l) for h, l in sorted(E)))
        print('def tV : List (Hi × Hi × Bool) := [%s]' % ', '.join(
            '(%s, %s, %s)' % (hi(a), hi(b), tf(f)) for a, b, f in sorted(V)))
        return
    print(f'closed: {len(W)} words, {len(R)} triples, {len(B)} pairs, {len(E)} left-end pairs, {len(V)} vanishings')
    print('failing cases:', dict(fails))
    print('words with bb:', [w for w in W if 'bb' in w], '; with rr:', [w for w in W if 'rr' in w])
    print(f'startK (100 rounds after groupStart): x = {s.x}, {len(gs)} groups, histories fit:',
          fit(R, B, E, gs, s.l) is not None)


if __name__ == '__main__':
    sys.setrecursionlimit(10 ** 6)
    threading.stack_size(1 << 28)
    t = threading.Thread(target=main)
    t.start()
    t.join()
