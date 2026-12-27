#!/usr/bin/env python3
"""The signals of lean/Stretch.lean, checked apart from Lean.

1. `raw_tests`: random stretches with random gaps are written on a tape and the machine itself is run, trip by trip.  The tape
   after the signal must be the one that the theorem gives (awake_keeps, falls_asleep, wakes, night, runs_through).
2. `words`: an awake stretch gets three times 0222, any word of 12 letters 0 and 2, and 0222 again.  From some unit on
   the trips it answers must be one of the signals: steady cycles; S and a waking signal in turn; or T.
"""
import itertools
import random
import sys
from collections import Counter

C = [(0, 8), (2, 6), (2, 6), (2, 6)]
S = [(2, 6), (0, 18), (0, 6), (0, 6), (0, 10)]
_a = [(2, 6)] * 4
_b = [(0, 14), (0, 6), (0, 10), (0, 6)]
_c = [(0, 12), (2, 6), (2, 6), (2, 6)]
A0 = _a + _b + [(0, 6), (0, 10)] + _a + _b + _a + _c
B0 = _a + _b + _a + _c + [(2, 6)] * 2 + _c
T = [(0, 8), (2, 6), (0, 6), (0, 10), (0, 6), (0, 6)] + [(2, 6)] * 3 + S + [(2, 6)] * 6 + [(0, 18), (0, 6), (0, 10), (0, 6)] + _a + _c
V6, U0 = '1110101010000', '11100'

# ---- 1. the machine itself
TM = {}
for s, w in zip('ABCDEF', '1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB'.split('_')):
    for r in (0, 1):
        t = w[3 * r:3 * r + 3]
        TM[s, r] = None if t == '---' else (int(t[0]), 1 if t[1] == 'R' else -1, t[2])


def cells(pad, units):
    """`pad` free cells, then the units with their gaps; the free cells alternate and end with 0 before a unit."""
    s = '10' * (pad // 2)
    for u, g in units:
        s += u + '10' * (g // 2)
    return [int(c) for c in s]


def wake(b, m):
    return (A0 if b else B0) + C * m


def raw_tests(n, seed):
    rnd = random.Random(seed)
    res = Counter()
    for _ in range(n):
        ks = [rnd.randrange(12) for _ in range(rnd.randint(1, 9))]
        b, m = rnd.random() < .5, rnd.randrange(4)
        # behind the stretch: 45 sleeping units, enough for any signal here; only the stretch is compared
        back = [rnd.randrange(6, 12) for _ in range(45)]
        lag, bb, new = 0, b, []
        for k in ks:
            lag += 1 if bb else 3
            new.append(k if bb else k + 4)
            bb = not bb
        asleep = [(U0, 18 + 4 * k) for k in ks]
        awake = [(V6, 14 + 4 * k) for k in ks]
        tail = [(U0, 18 + 4 * k) for k in back]
        cases = {
            'awake_keeps': (awake, C * m, awake),
            'falls_asleep': (awake, S, [(U0, 22 + 4 * k) for k in ks]),
            'wakes': (asleep, wake(b, lag + m), [(V6, 14 + 4 * k) for k in new]),
            'night': (asleep, wake(b, lag + m) + S, [(U0, 22 + 4 * k) for k in new]),
            'runs_through': ([(V6, 18 + 4 * k) for k in ks], C * m + T + C * (3 * len(ks) + 1),
                             [(V6, 30 + 4 * k) for k in ks])}
        for name, (before, sig, after) in cases.items():
            res[name, compare(before, sig, after, tail)] += 1
    return res


def compare(before, sig, after, tail):
    """Run `before` with the sleeping units `tail` behind it; the stretch alone is compared with `after`: the last gap
    also depends on the first unit of `tail`, so only the cells up to the end of the last unit count."""
    pad = 40 + 8 * len(sig)
    pad += pad % 2
    tape = cells(pad, before + tail)
    x = pad
    for q, e in sig:
        i, st = 0, 'AABD'[(q - x) % 4]
        while i >= 0:
            if i == len(tape):
                return 'reached the right end'
            w, d, st = TM[st, tape[i]]
            tape[i] = w
            i += d
        x += e - 8
    want = cells(x, after[:-1]) + [int(c) for c in after[-1][0]]
    return 'agrees' if tape[:len(want)] == want else 'DIFFERS'


# ---- 2. the abstract row: one table for a visit from the left, one for a visit from the right (lean/PairShapes.lean)
def hit_left(s, q):
    k, m = s
    return {('u2e', 0): (1, ('t', m), 3, 3, 0), ('u2e', 2): (0, ('u2o', m), 2, 4, 0),
            ('u2o', 0): (1, ('p', m), 4, 4, 2), ('u2o', 2): (0, ('u2e', m + 1), 2, 4, 0),
            ('u4e', 0): (1, ('z2', 0), 10 + 4 * m, 3, 0), ('u4e', 2): (0, ('u4o', m), 2, 4, 0),
            ('u4o', 0): (1, ('q', m), 4, 7, 2), ('u4o', 2): (0, ('u4e', m + 1), 2, 4, 0)}[k, q]


def hit_right(s):
    k, m = s
    if k == 'z2': return 0, ('u2e', 0), 0, 5, 0
    if k == 'p': return 1, ('q', m), 4, 5, 0
    if k == 'q': return (1, ('v', m - 1), 3, 4, 1) if m else (0, ('u4e', 0), 2, 5, 0)
    if k == 't': return 0, ('u2o', 0), 3 + 4 * m, 5, 0
    if k == 'v': return 1, ('p', 0), 7 + 4 * m, 5, 3


def trip(row, k, q, log):
    s, y = row[k]
    i, o = 8, hit_left(s, q % 4)
    while True:
        assert i >= 4 and y >= 4
        i, y0, y, s = i + o[2] - 4, y, y + o[3] - 4, o[1]
        if not o[0]:
            break
        assert y >= 8 and k + 1 < len(row)
        y += trip(row, k + 1, o[4] + y0 - 4, log) - 8
        o = hit_right(s)
    row[k] = [s, y]
    log[k].append((q % 4, i))
    return i


def middle(l):
    """The trips without the steady cycles at both ends."""
    i, j = 0, len(l)
    while l[i:i + 4] == C: i += 4
    while j > i + 3 and l[j - 4:j] == C: j -= 4
    return l[i:j]


def words(n, look):
    kinds = {'steady': [[], []], 'sleep, wake A / B': [S + A0, S + B0], 'sleep, wake B / A': [S + B0, S + A0], 'T': [T, T]}
    res = Counter()
    for w in itertools.product((0, 2), repeat=n):
        row = [[('u4o', 1), 42 + 4 * (k % 5)] for k in range(look)] + [[('u2e', 0), 42] for _ in range(60)]
        log = [[] for _ in row]
        p = d = 0
        for l in [0, 2, 2, 2] + [0, 2, 2, 2] * 2 + list(w) + [0, 2, 2, 2] * 60:
            p += l
            d += trip(row, 0, p + d, log) - 8
        m = [middle(l) for l in log[:look]]
        for name, (a, b) in kinds.items():
            good = [m[k] == (a if (look - 1 - k) % 2 else b) for k in range(look)]
            if good[-1] and good[-2]:
                first = look
                while first and good[first - 1]: first -= 1
                # steady means here that no disturbance is left at all
                res[name if name[:5] != 'sleep' else 'sleep, then A and B in turn', first] += 1
                break
        else:
            res['OTHER', 0] += 1
    return res


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    for (name, r), c in sorted(raw_tests(n, 1).items()):
        print(f'{name:14s} {c:5d} {r}')
    res = words(12, 14)
    for name in sorted({a for a, _ in res}):
        d = {f: c for (a, f), c in sorted(res.items()) if a == name}
        print(f'{sum(d.values()):5d} words: {name}; from unit {min(d) + 1} to {max(d) + 1} on  {d}')
