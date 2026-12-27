"""Tests sweep_rule.py of 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF on tapes that are not in the run.

  1. Takes tapes of the run, removes one whole unit near the left end, runs the machine to the next arrival at
     the left end, and compares with the rule.  This gives the two left-end cases that the run never shows.
  2. Takes tapes with a boundary 10 cells right of the stop, removes 6 cells so that it is 4 cells away (a case
     without a rule), and follows the machine for 12 sweeps.  Prints how many of these tapes halt, and the
     distance mod 6 between the T of a `T S S` and the boundary left of it when they do.

    python3 edited_tapes.py
"""
from collections import Counter, defaultdict
from sweep_rule import T, NoRule, sweep, machine_state, decode


def cut(t, lo, hi, at, n):
    """The tape without the n cells from position `at` on."""
    v = defaultdict(int)
    for x in range(lo - 1, hi + 3):
        if x < at:
            v[x] = t[x]
        elif x >= at + n:
            v[x - n] = t[x]
    return v


def one_sweep(t, p, q, lo, hi):
    """Runs to the next arrival at the left end; None if the machine halts first."""
    old = lo
    while True:
        if T[q, t[p]] is None:
            return None
        t[p], d, q = T[q, t[p]]
        p += d
        hi, lo = max(hi, p), min(lo, p)
        if lo < old and p == lo + 14:
            return p, q, lo, hi


def left_end():
    res = Counter()
    for n, t, p, q, lo, hi in machine_state(700000):
        marks = decode(t, p, q, lo, hi)
        i = next(j for j, m in enumerate(marks) if m[1] != '|')
        if n < 100000 or i < 6:
            continue
        u, pp, qq = defaultdict(int, t), p, q           # go right to the stop
        while pp < marks[i][0]:
            u[pp], d, qq = T[qq, u[pp]]
            pp += d
        for j in (2, 3, 4):
            a, size = marks[j][0], marks[j + 1][0] - marks[j][0]
            v = cut(u, lo, hi, a, size)
            new = marks[:j] + [(x - size, k) for x, k in marks[j + 1:]]
            s = one_sweep(v, pp - size, qq, lo, hi - size)
            res[s is not None and sweep(lo, new) == (s[2], decode(v, *s))] += 1
    print('one unit removed near the left end: rule right', res[True], 'wrong', res[False])


def close_boundary():
    halts, seen, left = 0, 0, Counter()
    for n, t, p, q, lo, hi in machine_state(4000000):
        marks = decode(t, p, q, lo, hi)
        i = next(j for j, m in enumerate(marks) if m[1] != '|')
        if n < 20000 or marks[i][1] != 'S' or i < 2 or i + 1 == len(marks) or marks[i + 1][0] - marks[i][0] != 10:
            continue
        x = marks[i][0]
        want = marks[:i + 1] + [(y - 6, k) for y, k in marks[i + 1:]]
        v = next((v for v in (cut(t, lo, hi, c, 6) for c in range(x - 1, x + 8))
                  if decode(v, p, q, lo, hi - 6) == want), None)
        if v is None:
            continue
        seen += 1
        s, m = (p, q, lo, hi - 6), want
        for _ in range(12):
            s = one_sweep(v, *s)
            if s is None:
                j = next(j for j, k in enumerate(m) if k[1] != '|')
                halts += 1
                left[''.join(k for _, k in m[j:j + 3]), (m[j][0] - m[j - 1][0]) % 6] += 1
                break
            m = decode(v, *s)
    print(f'boundary moved to 4 cells after the stop: {halts} of {seen} tapes halt within 12 sweeps;'
          f' at the halt (stop marks, distance to the left mod 6): {dict(left)}')


if __name__ == '__main__':
    left_end()
    close_boundary()
