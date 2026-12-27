"""Why the last long unit x of 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF stays long: two measurements.

    python3 unit_balance.py            the balance: x plus the sum of (unit - 12) from the right end up to a mark,
                                       at visits to the right end over 16,000 sweeps of sweep_rule.py
    python3 unit_balance.py --random K 60 random tapes with x near 150, in which every K + 1 neighbouring marks
                                       are taken from the run; counts how many reach the case that has no rule
                                       (a boundary 4 cells after an S) within 4,000 sweeps
"""
import random
import sys
from collections import Counter, defaultdict
from sweep_rule import NoRule, machine, sweep


def start():
    return next((lo, a) for n, lo, a in machine(10 ** 6) if n > 20000)


def long_unit(a):
    return (a[-2][0] - a[-3][0] - 1) // 2


def balance():
    s, ends, rows = start(), 0, []
    for k in range(16000):
        visit = all(m[1] == '|' for m in s[1][:-1])
        s = sweep(*s)
        if visit:
            ends += 1
            p = [q for q, _ in s[1]]
            h = [long_unit(s[1])]
            for i in range(len(p) - 3, 0, -1):
                h.append(h[-1] + (p[i] - p[i - 1] - 25) / 2)
            rows.append((ends, h))
    for ends, h in rows[::len(rows) // 10]:
        print(f'visit {ends}: x = {h[0]}, balance at the left end {h[-1]:.0f}')
    units = [(q - p - 1) // 2 for p, q in zip(p, p[1:])][20:1500]
    odd = [u for u in units if u != 12]
    print('settled units', dict(Counter(units)), '; 3 and 21 alternate:', all(u != v for u, v in zip(odd, odd[1:])))
    print('x minus balance at the left end: from', min(h[0] - h[-1] for _, h in rows), 'to',
          max(h[0] - h[-1] for _, h in rows))


def words(k):
    """Words of the run from right to left, as pieces of length k and what follows them."""
    s, after, ends = start(), defaultdict(list), []
    for n in range(9000):
        s = sweep(*s)
        if n % 8 == 0:
            lo, a = s
            w = [(a[j][1], a[j][0] - (a[j - 1][0] if j else lo)) for j in range(len(a) - 1, -1, -1)]
            ends.append(w[:k + 1])
            for i in range(1, len(w) - k):
                after[tuple(w[i:i + k])].append(w[i + k])
    return after, ends


def random_tapes(k):
    after, ends = words(k)
    res = Counter()
    for seed in range(60):
        rng = random.Random(seed)
        w = list(rng.choice(ends))
        while len(w) < 400 or w[-1][1] != 25:
            nxt = after.get(tuple(w[-k:]))
            if not nxt or len(w) > 700:
                w = list(rng.choice(ends))
            else:
                w.append(rng.choice(nxt))
        w[1] = (w[1][0], w[1][1] % 6 + 300)
        w.append(('|', rng.choice([9, 17, 19])))
        x, a = 0, []
        for kind, gap in w:
            a.append((x, kind))
            x -= gap
        s = x, a[::-1]
        try:
            for _ in range(4000):
                s = sweep(*s)
            res['4,000 sweeps with a rule'] += 1
        except NoRule as e:
            res['no rule: ' + str(e.args)] += 1
    print(f'pieces of {k + 1} marks:', dict(res))


if __name__ == '__main__':
    if sys.argv[1:2] == ['--random']:
        random_tapes(int(sys.argv[2]))
    else:
        balance()
