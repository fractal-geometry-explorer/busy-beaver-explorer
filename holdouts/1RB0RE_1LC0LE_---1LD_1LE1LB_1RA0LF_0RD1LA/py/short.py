"""What a far block without words does: writes lean/ShortTable.lean.
usage: python3 short.py | diff - ../lean/ShortTable.lean      (5 s)

The far end is words, a separator 4 or 4 4, two empty blocks and N ones, with nothing or a barrier 6 10 before X.  A pass
over it starts as (A, 1 :: (y + 2) :: l) and ends as (C, (y + 1) :: l, 4 :: ...) for a y that is not known: ('Y', c) is the
number y + c, and the list on the left goes on behind it.  At most 4 such passes give a far end made of plain words again."""
import endings
from endings import Stuck, isn, norm, step, W, it


def isY(x): return not isn(x) and x[0] == 'Y'


def bump(l, k, right, old=endings.bump):
    if l and isY(l[0]): return [('Y', l[0][1] + k)] + l[1:]
    if not l and not right: raise Stuck('left end')
    return old(l, k, right)


endings.bump = bump


def pass_(p, a, b):
    """One pass over p, X with a + b j passes before it: the list left behind and the count."""
    q, l, X = 'A', [1, ('Y', 2)], (a, b)
    for _ in range(3000):
        l = norm(l, 0); p = norm(p, 1)
        if q == 'C' and l == [('Y', 1)] and p and p[0] == 4: return norm(p[1:], 1), X[0], X[1]
        if q == 'A' and not p and len(l) > 1 and isY(l[1]):
            c = l[1][1]
            if l[0] != 1 or c < 2: raise Stuck('Y')
            q, l, p, X = 'C', [('Y', c - 1)] + l[2:], [4], (X[0] + 1, X[1]); continue
        if q == 'E' and isY(l[0]):
            if l[0][1] < 3: raise Stuck('Y')
            q, l, p = 'A', [('Y', l[0][1] - 2)] + l[1:], [1] + p; continue
        s = step(q, l, p, X)
        if s is None: raise Stuck('halt')
        q, l, p, X = s
    raise Stuck('long')


def plain(p):
    """Words, k of them at least, and then nothing or two empty blocks."""
    i = 0
    while i < len(p) and (p[i] == 6 or p[i] in (W, ('W', 2), ('W', 3))): i += 1
    return W in p[:i] and (i == len(p) or p[i:i + 2] == [0, 0])


def find(sep, bar, r):
    for c in range(12 + r, 54, 12):
        for h in range(1, 7):
            start = [6] * h + [W] + sep + [0, 0, ('B', c)] + bar
            p, a, b = start, 0, 0
            for n in range(1, 5):
                try: p, a, b = pass_(p, a, b)
                except Stuck: break
                if plain(p): return start, n, p, a, b
    raise SystemExit(f'no row for {sep} {bar} {r}')


def row(e):
    s, n, p, a, b = e
    return '⟨[%s], %d, [%s], %d, %d⟩' % (', '.join(map(it, s)), n, ', '.join(map(it, p)), a, b)


if __name__ == '__main__':
    rows = [find(s, b, r) for s in ([4], [4, 4]) for b in ([], [6, 10]) for r in range(12)]
    here = __file__.rsplit('/', 1)[0] if '/' in __file__ else '.'
    print(open(here + '/short_table.txt').read().replace('ROWS', '  ' + ',\n  '.join(map(row, rows))), end='')
