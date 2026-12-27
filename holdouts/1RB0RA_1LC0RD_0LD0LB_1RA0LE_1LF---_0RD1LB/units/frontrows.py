"""Rows whose gaps never shrink.  The left edge, then unit after unit, each far from the next: every unit is fed with the periodic rhythm of
the units before it until it repeats.  A cycle gives its speed (cells per trip of the head from the left edge; the edge moves 1 cell left per trip) and the rhythm it hands on.
A next unit is kept only if it is not faster to the left than the one before: then the gap between them never closes.
usage: python3 frontrows.py DEPTH"""
import sys
from fractions import Fraction as F
from functools import lru_cache
RULE = {}
for i, t in enumerate('1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB'.split('_')):
    for b in (0, 1):
        x = t[3 * b:3 * b + 3]; RULE[i, b] = None if x == '---' else (int(x[0]), 1 if x[1] == 'R' else -1, 'ABCDEF'.index(x[2]))
PS = (0, 0, 1, 3); PB = (1, 0, 1, 0)
@lru_cache(None)
def visit(cells, idx):
    """idx: phase index of the head one cell left of the unit; None: it comes from the right.
    -> 'L' or 'R', cells, shift of the first cell, exit phase (index - position, from the old first cell)"""
    n = len(cells); P = 60; t = [0] * P + list(map(int, cells)) + [0] * P
    for i in range(P - 1, -1, -1): t[i] = 1 - t[i + 1]
    for i in range(P + n, n + 2 * P): t[i] = 1 - t[i - 1]
    if idx is not None: p = P - 1; s = PS[idx]; assert t[p] == PB[idx]; t[:p] = [1 - x for x in t[:p]]
    else: p = P + n; s = 2 if t[p] else 1; t[p + 1:] = [1 - x for x in t[p + 1:]]
    lo, hi = (P - 1, P + n - 1) if idx is not None else (P, P + n)
    while True:
        b = t[p]
        if p < lo and ((s == 2 and b) or (s == 1 and not b)): t[:p + 1] = [1 - x for x in t[:p + 1]]; side = 'L'; ph = None; break
        if p > hi:
            j = [q for q in range(4) if PS[q] == s and PB[q] == b]
            if j: t[p:] = [1 - x for x in t[p:]]; side = 'R'; ph = (j[0] - (p - P)) % 4; break
        r = RULE[s, b]
        if r is None: return None
        t[p] = r[0]; lo = min(lo, p); hi = max(hi, p); p += r[1]; s = r[2]
        assert 3 < p < len(t) - 3, 'long'
    w = [i for i in range(len(t) - 1) if t[i] == t[i + 1]]
    if not w: return side, '', 0, ph
    return side, ''.join(map(str, t[w[0]:w[-1] + 2])), w[0] - P, ph
def feed(unit, word, first):
    """unit (cells, head left, first cell at 0) fed for ever with phases first, first + word[0], ...: -> cycle (letters out, visits of letters in, shift) or None"""
    x = 0; ph = first; i = 0; seen = {}; out = []; used = 0; last = None; cells = unit
    while True:
        key = (cells, x % 4, i, ph)
        if key in seen:
            a, b, c = seen[key]; o = out[a:]
            return cells, [(o[k] - o[k - 1]) % 4 for k in range(len(o))], used - b, x - c   # o[0]-o[-1] closes the circle: checked by the caller
        seen[key] = (len(out), used, x)
        if len(cells) == 0: return None
        idx = (ph + x - 1) % 4
        if PB[idx] == int(cells[0]): return None
        r = visit(cells, idx); used += 1; ph = (ph + word[i]) % 4; i = (i + 1) % len(word)
        while True:
            if r is None: return 'halt'
            if r[0] == 'R': out.append((r[3] - x) % 4)
            x += r[2]; cells = r[1]
            if r[0] == 'L' or not cells: break
            r = visit(cells, None)
def primitive(w):
    n = len(w)
    for d in range(1, n + 1):
        if n % d == 0 and w[:d] * (n // d) == w: w = w[:d]; break
    return min(w[i:] + w[:i] for i in range(len(w)))
if __name__ == '__main__':
    units = [('111' + '01' * m + z) for m in range(0, 9) for z in ('00', '0000')] + ['00', '11', '0000']
    level = {((0, 2), F(1), F(-1)): 'edge'}; depth = int(sys.argv[1]); seen = set()
    for k in range(1, depth + 1):
        new = {}; shrink = 0
        for (word, rate, v), path in level.items():                 # rate: letters per trip from the left edge; v: speed of the last unit
            for u in units:
                for first, rot in [(f, i) for f in range(4) for i in range(len(word))]:
                    r = feed(u, word[rot:] + word[:rot], first)
                    if r is None: continue
                    if r == 'halt': print('halt', path, u); continue
                    cells, o, used, dx = r
                    if not o: continue
                    speed = F(dx) / used * rate
                    if speed < v: shrink += 1; continue
                    key = (primitive(tuple(o)), F(len(o)) / used * rate, speed)
                    new.setdefault(key, path + ' | %s%d v=%s' % ('u' if cells[-4:] != '0000' else 'v', len(cells) - (5 if cells[-4:] != '0000' else 7), speed))
        level = {x: p for x, p in new.items()}; print('units', k, 'rhythms', len(level), 'closing', shrink)
        for (w, r, v), p in sorted(level.items(), key=lambda z: (len(z[0][0]), z[0][0]))[:int(sys.argv[2]) if len(sys.argv) > 2 else 12]: print('  ', ''.join(map(str, w))[:60], len(w), 'letters per trip', r, 'speed', v, ' ', p)
