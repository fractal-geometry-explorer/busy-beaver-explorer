"""How many heads from outside does the pair 00 1 00 need, with j single defects standing left of it?  (README, section 11)
usage: python3 holdouts/halving-cascade/py/senders.py [J]        (all rows up to J defects, default 4)
The defects stand far apart, so by the rules of lean/Defects.lean only the gaps mod 4 count, and the system is finite.  The
search is exact.  A row right of the head: (gap in front, kind), kind 0: a run of 2, 2: a run of 4, or the pair in its four
stages A (00 1 00), B (1111 00), C (11 00), D (000)."""
import collections
import itertools
import sys


def shift(row, d):
    return [((row[0][0] + d) % 4, row[0][1])] + row[1:] if row else row


def play(v, row, p, left=None):
    """A head comes in from the left on a cell v in phase p (1 passes, 0 turns); or, with `left`, it has just left the pair to
    the left, on a cell v, with the defects `left` in front of it and p cells of ground to the last.  Returns the row when the
    head has gone out to the left, 'HALT', or 'OUT' when a head has passed the pair."""
    L, R, g, right = [], list(row), 0, True
    if left is not None:
        L, right, g = list(left), False, p
    while True:
        if right:
            n, k = R[0]
            for _ in range(n):
                p ^= v
                v ^= 1
            g, R[0], rest = (g + n) % 4, (0, k), R[1:]
            if isinstance(k, str):
                if p == 1:
                    return 'OUT'
                if k == 'D':
                    return 'HALT'
                if k == 'A':
                    v, g = 1, (g - 1) % 4
                R, right = [{'A': (0, 'B'), 'B': (2, 'C'), 'C': (1, 'D')}[k]], False
            elif p == 1:
                L.append((g, k))
                g, R, v, p = 0, rest, 1 - v, 0
            else:
                right = False
                if v == 1:
                    R = [(2, 0)] + rest if k else [(1, 0)] + shift(rest, -1)
                else:
                    v, g, R = 1, (g - 1) % 4, [(0, 2)] + shift(rest, -1)
        else:
            v ^= g & 1
            R = shift(R, g)
            if not L:
                return v, tuple(R)
            g, k = L.pop()
            if v == 1:
                g, R = (g - 1) % 4, [(0, 0)] + shift(R, 1)
            else:
                L.append((g, 0) if k else ((g - 1) % 4, 0))
                g, right, p = (2 if k else 1), True, 0


def rows(j):
    """(gap from the head to the last defect, defects from left to right); 0000 only on colour 0"""
    for gs in itertools.product(range(4), repeat=j + 1):
        for ks in itertools.product((0, 2), repeat=j):
            c, ok = 0, True
            for i in range(j - 1, -1, -1):
                c ^= gs[i + 1] & 1
                ok = ok and not (ks[i] and c)
                c ^= 1
            if ok:
                yield gs[-1], tuple(zip(gs, ks))


def main(top):
    print('defects  rows  halt with no head from outside | fewest heads from outside if at most K changes of phase in a row come in')
    for j in range(top + 1):
        first = [play(0, ((0, 'A'),), g, L) for g, L in rows(j)]
        G, todo = {}, [r for r in first if isinstance(r, tuple)]
        while todo:
            s = todo.pop()
            if s not in G:
                G[s] = [play(*s, p) for p in (0, 1)]
                todo += [x for x in G[s] if isinstance(x, tuple)]
        out = []
        for K in range(4):
            seen = {(s, p, 0) for s in first if isinstance(s, tuple) for p in (0, 1)}
            dq, best = collections.deque((x, 1) for x in seen), None
            while dq:
                (s, p, k), d = dq.popleft()
                r = G[s][p]
                if r == 'HALT':
                    best = d
                    break
                if r != 'OUT':
                    for q in (0, 1):
                        y = (r, q, k + 1 if q != p else 0)
                        if y[2] <= K and y not in seen:
                            seen.add(y)
                            dq.append((y, d + 1))
            out.append('K=%d: %s' % (K, best or 'never'))
        print('%7d %5d %5d | %s' % (j, len(first), first.count('HALT'), ', '.join(out)))


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
