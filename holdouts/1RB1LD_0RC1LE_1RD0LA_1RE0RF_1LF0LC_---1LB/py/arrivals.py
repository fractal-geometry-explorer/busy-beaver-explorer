#!/usr/bin/env python3
"""The step from one arrival to the next, for 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB.

Notation as in narrow_shape.py.  An arrival is the first start at the left end, F on the leftmost 1, whose word is
    P  (0.3)^k  2.m  END        (k, m large; END one of the three ends of narrow_shape.py)
with a new END.  P is the front; a front may hold a side count, a large number put away for later.  V = m + 10 k.
In the run m - 5k is small as long as the front holds no side count; the starts here keep to that, since for other ratios of m and k the step can differ.

  arrivals.py table            the 36 rules from the narrow shape (front 0.2): V mod 12 and the end fix the step
  arrivals.py fronts N         from the narrow shape, N random k each time: every front without a side count, and any halt
  arrivals.py real SEC         the machine's own run: each step between fronts without a side count, against the rule
"""
import random
import sys
import time
from collections import Counter
from multiprocessing import Pool

from list_map import Halt, Run, St
from narrow_shape import ENDS, pairs, word

END = list(ENDS)
H = 1000  # numbers above this count as large
P = 2 ** 60 * 3 ** 40 * 5  # period of the remainders tried in "real"
NARROW = (7, (((0, 2), 1),))
STARTS = [0, 2, 5, 7, 10, 12]  # m - 5k for the starts: m mod 5 is 0 or 2, and V = 15k + (m - 5k) takes every remainder


def arrival(s):
    """((first block, front), end, k, m) if the word has the shape above; -1 in the front marks a side count"""
    R = s.R[::-1]
    i = len(R) - 1
    while i >= 0 and R[i][0][1] <= H and R[i][1] <= H:
        i -= 1
    if i < 1 or R[i][0][0] != 2 or R[i][0][1] <= H or R[i][1] != 1 or R[i - 1][0] != (0, 3) or R[i - 1][1] <= H:
        return None
    w = word(R[i + 1:])
    if w in ENDS:
        front = tuple(((z, c if c <= H else -1), n if n <= H else -1) for (z, c), n in R[:i - 1])
        return (s.cur[1], front), ENDS[w], R[i - 1][1], R[i][0][1]


def follow(r, e, cap):
    """run on to the next arrival at another end than e; None when cut off after cap list steps"""
    while r.n < cap:
        r.one()
        s = r.s
        if not s.L and (s.m, s.b) == ("F", 1) and s.cur:
            a = arrival(s)
            if a and a[1] != e:
                return a


def step(front, e, k, m, cap=10 ** 5):
    s = St("F", 1, (), (0, front[0]), ())
    for x in pairs(END[e - 1])[::-1]:
        St.push(s.R, x)
    s.R += [[(2, m), 1], [(0, 3), k]] + [list(x) for x in front[1][::-1]]
    try:
        return follow(Run(s), e, cap)
    except Halt:
        return "HALT"


def job(a):
    front, e, d, k = a
    return step(front, e, k, 5 * k + d)


def show(front):
    f = lambda v: "#" if v < 0 else v
    return "%d[%s]" % (front[0], " ".join(f"{z}.{f(c)}" + ("" if n == 1 else f"^{f(n)}") for (z, c), n in front[1]))


def sides(front):
    return sum((c < 0) + (n < 0) for (z, c), n in front[1])


def table():
    for e in (1, 2, 3):
        for v in range(12):
            got = set()
            for d in STARTS * 4:
                k = random.randrange(10 ** 9, 10 ** 11)
                while (15 * k + d) % 12 != v:
                    k = random.randrange(10 ** 9, 10 ** 11)
                    d = random.choice(STARTS)
                f, e2, k2, m2 = step(NARROW, e, k, 5 * k + d)
                got.add((show(f), e2, 4 * (m2 + 10 * k2) - 5 * (15 * k + d)))
            assert len(got) == 1, (e, v, got)
            f, e2, b = got.pop()
            print(f"end {e}, V = {v:2} mod 12:  V to (5 V {'-' if b < 0 else '+'} {abs(b)})/4, end {e2}, front {f}")


def fronts(n):
    rnd = random.Random(1)
    todo = [(NARROW, e, d) for e in (1, 2, 3) for d in STARTS]
    seen, side, res, tried, late = set(todo), set(), Counter(), 0, 0
    with Pool() as pool:
        while todo:
            jobs = [q + (rnd.randrange(10 ** 9, 10 ** 11),) for q in todo for _ in range(n)]
            tried, todo = tried + len(todo), []
            for q, x in zip(jobs, pool.imap(job, jobs, chunksize=16)):
                res["cut off" if x is None else "halt" if x == "HALT" else "arrived"] += 1
                if x == "HALT":
                    print("HALT", show(q[0]), *q[1:])
                elif x and sides(x[0]):
                    side.add(show(x[0]))
                elif x:
                    y = x[0], x[1], x[3] - 5 * x[2]
                    if y not in seen:
                        seen.add(y)
                        todo.append(y)
    plain = sorted({show(f) for f, _, _ in seen})
    d = [d for _, _, d in seen]
    print(f"{tried} triples of front, end and m - 5k, {n} random k for each: {dict(res)}; m - 5k from {min(d)} to {max(d)}")
    print(f"{len(plain)} fronts without a side count:", "; ".join(plain))
    print(f"and {len(side)} fronts with side counts, one step away")


def real(sec):
    t, r, e, last, c, runs = time.time(), Run(), 0, None, Counter(), 0
    while time.time() - t < sec:
        a = follow(r, e, float("inf"))
        c["arrivals"] += 1
        if last and last[2] > 10 ** 5 and not sides(last[0]):
            f, e, k, m = last
            x = [step(f, e, k % P + i * P, 5 * (k % P + i * P) + m - 5 * k) for i in (9, 10)]
            if None in x:
                c["cut off"] += 1
            else:
                assert "HALT" not in x and all(y[:2] == a[:2] for y in x), (last, a, x)
                if not sides(a[0]):
                    assert all(x[0][h] + (k // P - 9) * (x[1][h] - x[0][h]) == a[h] for h in (2, 3))
                    c["k and m as predicted"] += 1
                c["front and end as predicted"] += 1
        if last:
            c["end moved by two"] += a[1] != last[1] % 3 + 1
            assert a[1] == last[1] % 3 + 1 or sides(last[0])
        last, e = a, a[1]
    print(dict(c), "V now has", len(str(a[3] + 10 * a[2])), "digits")


if __name__ == "__main__":
    what, *a = sys.argv[1:] or ["help"]
    if what == "table":
        table()
    elif what == "fronts":
        fronts(int(a[0]))
    elif what == "real":
        real(float(a[0]))
    else:
        print(__doc__)
