#!/usr/bin/env python3
"""The shape the run of 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB returns to, and a tape close to it that halts.

A pair z.c stands for the cells 0 0^z 1^(c+3) (see list_map.py).  The narrow shape, with the head in F on the leftmost 1:
    1^11  0.2  (0.3)^k  2.m  END,   END one of  0.3 0.12 0.3 2.2 | 0.2 0.2 2.2 2.2 0.3 2.2 | 2.7 0.3 2.2

  narrow_shape.py halt              runs three tapes with a usual left end and short blocks behind it; they halt
  narrow_shape.py returns SEED SEC  random k and m near 10^10: how often the run comes back to the narrow shape, and which tails occur
"""
import random
import sys
import time
from collections import Counter

from list_map import TM, Halt, Run, St

ENDS = {"0.3 0.12 0.3 2.2": 1, "0.2 0.2 2.2 2.2 0.3 2.2": 2, "2.7 0.3 2.2": 3}
BIG = 10 ** 5


def pairs(text):
    return [tuple(map(int, w.split("."))) for w in text.split()]


def halt():
    delta = {(q, b): TM[7 * q + 3 * b:7 * q + 3 * b + 3] for q in range(6) for b in range(2)}
    for word in ("2.7 0.15", "2.7 0.10 0.20", "2.12 2.2 0.17"):
        word = "0.2 0.1 0.3 0.5 0.5 " + word
        cells = "1" * 11 + "".join("0" * (z + 1) + "1" * (c + 3) for z, c in pairs(word))
        tape, p, q, n = dict(enumerate(map(int, cells))), 0, 5, 0
        while delta[q, tape.get(p, 0)] != "---":
            w, d, r = delta[q, tape.get(p, 0)]
            tape[p] = int(w)
            p += 1 if d == "R" else -1
            q, n = "ABCDEF".index(r), n + 1
            assert n < 10 ** 6
        print(f"halts after {n} steps, F on the leftmost cell of {cells}")


def start(k, m, end):
    s = St("F", 1, (), (0, 7), ())
    for x in pairs(end)[::-1]:
        St.push(s.R, x)
    s.R += [[(2, m), 1], [(0, 3), k], [(0, 2), 1]]
    return Run(s)


def word(runs):
    f = lambda v: "#" if v >= 60 else v
    return " ".join(f"{z}.{f(c)}" + (f"^{f(n)}" if n > 3 else f" {z}.{f(c)}" * (n - 1)) for (z, c), n in runs)


def back(k, m, end, cap):
    """run to the next start of a phase in the narrow shape; the tails met on the way"""
    r, tails, last = start(k, m, end), [], (k, m)
    r.one()
    while r.n < cap:
        s = r.s
        if not s.L and (s.m, s.b, s.cur) == ("F", 1, (0, 7)):
            R = s.R[::-1]
            if len(R) > 2 and R[0] == [(0, 2), 1] and R[1][0] == (0, 3) and R[1][1] > BIG and R[2][0][0] == 2 \
                    and R[2][0][1] > BIG and R[2][1] == 1:
                k2, m2, tail = R[1][1], R[2][0][1], word(R[3:])
                if not tails or tail != tails[-1]:
                    tails.append(tail)
                if tail in ENDS and (tail != end or m2 + 10 * k2 != last[1] + 10 * last[0]):
                    return k2, m2, tail, tails
        r.one()
    return None


def returns(seed, sec):
    random.seed(seed)
    t, n, cut, tails, moves = time.time(), 0, 0, Counter(), Counter()
    while time.time() - t < sec:
        end = random.choice(list(ENDS))
        k, m = random.randrange(10 ** 9, 10 ** 11), 5 * random.randrange(10 ** 9, 10 ** 11) + random.choice((0, 2))
        try:
            x = back(k, m, end, 400000)
        except Halt:
            print("HALT", k, m, end)
            continue
        if x is None:
            cut += 1
            continue
        n += 1
        moves[ENDS[end], ENDS[x[2]]] += 1
        tails.update(set(x[3]))
    print(f"{n} starts came back, {cut} were cut off after 400,000 list steps")
    print("from end to end:", dict(sorted(moves.items())))
    for w, c in tails.most_common():
        print(f"{c:6}  {w}")


if __name__ == "__main__":
    what, *a = sys.argv[1:] or ["help"]
    if what == "halt":
        halt()
    elif what == "returns":
        returns(int(a[0]), float(a[1]))
    else:
        print(__doc__)
