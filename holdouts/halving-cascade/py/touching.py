"""Two touching defects of the core on alternating ground: every case, for every order of heads (README, section 10).
usage: python3 holdouts/halving-cascade/py/touching.py
A word is what stands on the ground; the head comes from the left in the turning (T) or the passing (P) phase, or from the right.
Followed until the defects part, vanish or the core stops (HALT)."""
from collections import deque

T = {('b', 0): (1, 1, 'c'), ('b', 1): (0, 1, 'b'), ('c', 1): (0, 1, 'a'), ('a', 0): (1, 1, 'b'), ('a', 1): (0, -1, 'f'),
     ('f', 0): (1, -1, 'a'), ('f', 1): (1, -1, 'f')}
RIGHT = {('b', 0), ('c', 1), ('a', 0), ('b', 1)}
LEFT = {('f', 0), ('a', 1)}
W = 60


def visit(word, side, phase):
    """one visit of the head: (side it leaves by, word left) or 'HALT'"""
    n, t = len(word), {i: int(c) for i, c in enumerate(word)}
    for k in range(1, W):   # the ground the head has crossed is exchanged
        t[-k] = t[0] ^ (k & 1) ^ (side == 'L')
        t[n - 1 + k] = t[n - 1] ^ (k & 1) ^ (side == 'R')
    if side == 'L':
        p, s = 0, {('T', 0): 'b', ('T', 1): 'c', ('P', 0): 'a', ('P', 1): 'b'}[phase, t[0]]
    else:
        p, s = n - 1, 'a' if t[n - 1] else 'f'
    lo, hi = 0, n - 1
    while not (p < lo and (s, t[p]) in LEFT) and not (p > hi and (s, t[p]) in RIGHT):
        lo, hi = min(lo, p), max(hi, p)
        if (s, t[p]) == ('c', 0):
            if t[p + 1] == 0:
                return 'HALT' if t[p + 2] else '000'
            w, d, s = 1, -1, 'f'
        else:
            w, d, s = T[s, t[p]]
        t[p] = w
        p += d
    out = 'R' if p > hi else 'L'
    for x in (range(p, n - 1 + W) if out == 'R' else range(-W + 1, p + 1)):
        t[x] ^= 1
    d = [x for x in range(-W + 1, n - 2 + W) if t[x] == t[x + 1]]
    return (out, ''.join(str(t[x]) for x in range(d[0], d[-1] + 2))) if d else (out, '')


def parted(word, side):
    """no two runs touch, and each is 11, 00, 1111 (right of the head) or 0000 (left of it)"""
    runs, i = [], 0
    while i < len(word):
        j = i
        while j < len(word) and word[j] == word[i]:
            j += 1
        if j - i >= 2:
            runs.append((word[i:j], i, j))
        i = j
    big = '1111' if side == 'L' else '0000'
    return all(r[0] in ('11', '00', big) for r in runs) and all(a[2] < b[1] for a, b in zip(runs, runs[1:]))


def table():
    todo = deque([('L', w) for w in ('1100', '0011', '001111', '111100')] + [('R', w) for w in ('1100', '0011', '000011', '110000')])
    seen = {}
    while todo:
        q = todo.popleft()
        if q in seen:
            continue
        seen[q] = {}
        for phase in ('T', 'P') if q[0] == 'L' else ('',):
            r = visit(q[1], q[0], phase)
            seen[q][phase] = r
            if r != 'HALT' and r[1] and not parted(r[1], r[0]):
                todo.append(r)
    return seen


if __name__ == '__main__':
    t = table()
    print(len(t), 'cases')
    for (side, w), v in t.items():
        for phase, r in v.items():
            e = r if r == 'HALT' else 'vanish' if not r[1] else r[1] + (' parted' if parted(r[1], r[0]) else '') + ', head ' + r[0]
            print(f'{w:8} head from {side} {phase:1}  ->  {e}')
