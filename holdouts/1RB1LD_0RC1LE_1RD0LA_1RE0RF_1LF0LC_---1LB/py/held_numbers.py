#!/usr/bin/env python3
"""Numbers that the run holds in its front: how small can they get?  For 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB, with the block map of list_map.py.

  held_numbers.py walk N SEC            N runs of SEC seconds from narrow shapes with k near 10^60: the fronts and pieces between the numbers,
                                        how many numbers are held, and how much smaller the smallest is than the largest
  held_numbers.py remainders            shapes with one held number: does the next arrival depend on remainders only?
  held_numbers.py shrink SEED ROUNDS    search for remainders that make the held numbers small: each round changes the numbers a little in 800
                                        ways, runs on, and keeps the 16 tapes with the smallest number (about 3 s a round on 4 cores)
"""
import random
import sys
import time
from collections import Counter
from math import log10
from multiprocessing import Pool

from arrivals import END, STARTS, pairs, show, sides, step
from list_map import Halt, Run, St

LOW, BIG = 60, 10 ** 9  # up to LOW a count belongs to a piece; numbers above BIG are followed; between them stand loop counters
TESTED = ["7 0.2 0.3^# 2.2", "7 0.2 0.3^# 0.2", "7 0.2 0.3^# 2.7", "1 3.2 2.7 0.2^#", "1 1.3 0.6 0.2^# 0.1", "1 3.2 0.3^3 0.2^#", "1 3.2 2.2 0.3^# 2.7",
          "1 1.3 0.3 2.2 0.3^# 2.12", "1 3.2 0.3 0.1 0.3^# 0.1", "7 0.2 0.3^# 0.1 0.3 0.5 0.2"]


def tape(first, R):
    s = St("F", 1, (), (0, first), ())
    s.R += [list(x) for x in R]
    return Run(s)


def narrow(k, d, e):
    return [[x, 1] for x in pairs(END[e])[::-1]] + [[(2, 5 * k + d), 1], [(0, 3), k], [(0, 2), 1]]


def left_starts(r, more):
    while more():
        r.one()
        s = r.s
        if not s.L and (s.m, s.b) == ("F", 1) and s.cur:
            yield s


def numbers(R):
    return [v for (z, c), n in R for v in (c, n) if v > BIG]


def words(first, R):
    """the front and the pieces; numbers as # (with c mod 5 for a block)"""
    out, cur = [], [str(first)]
    for (z, c), n in R[::-1]:
        if c > LOW or n > LOW:
            out.append(" ".join(cur))
            cur = [f"{z}.#{c % 5}" if c > LOW else f"{z}.{c}^#"]
        else:
            cur.append(f"{z}.{c}" + (f"^{n}" if n > 1 else ""))
    return out + [" ".join(cur)]


def walk_one(a):
    seed, sec = a
    rnd = random.Random(seed)
    r = tape(7, narrow(rnd.randrange(10 ** 59, 10 ** 60), rnd.choice(STARTS), rnd.randrange(3)))
    end, fronts, pieces, held, ratio = time.time() + sec, set(), set(), Counter(), Counter()
    for s in left_starts(r, lambda: time.time() < end):
        v = numbers(s.R)
        held[len(v)] += 1
        ratio[int(2 * log10(max(v) / min(v))) / 2] += 1
        if not any(LOW < x <= BIG for (z, c), n in s.R for x in (c, n)):
            f, *p = words(s.cur[1], s.R)
            fronts.add(f)
            pieces.update(p)
    return fronts, pieces, held, ratio


def walk(n, sec):
    F, P, H, Q = set(), set(), Counter(), Counter()
    with Pool(4) as pool:
        for i, (f, p, h, q) in enumerate(pool.imap(walk_one, [(i, sec) for i in range(n)]), 1):  # a halt would raise Halt
            F |= f
            P |= p
            H += h
            Q += q
            if i % max(1, n // 8) == 0:
                print(sum(H.values()), "starts at the left end,", len(F), "fronts,", len(P), "pieces")
    print("numbers held:", dict(sorted(H.items())))
    print("log10 of largest/smallest, rounded down to halves:", dict(sorted(Q.items())))


def remainders():
    rnd, period, same = random.Random(3), 2 ** 12 * 3 ** 8 * 5 ** 3, Counter()
    for text in TESTED:
        f, *body = text.split()
        for e in (1, 2, 3):
            rk, rj, d, got = rnd.randrange(period), rnd.randrange(period), rnd.choice(STARTS), set()
            for size in (10 ** 4, 10 ** 9, 10 ** 20):
                k = rk + period * rnd.randrange(size, 3 * size)
                j = rj + period * rnd.randrange(size // 40, size // 2)
                front = []
                for w in body:
                    w, _, n = w.partition("^")
                    front.append((pairs(w)[0], j if n == "#" else int(n or 1)))
                a = step((int(f), tuple(front)), e, k, 5 * k + d)
                got.add(a if a is None or a == "HALT" else (show(a[0]), a[1]))
            same[len(got) == 1, None in got, "HALT" in got] += 1
    print("(same front and end at all three sizes, some cut off, some halted):", dict(same))


def nudge(R, rnd):
    """other remainders: every number a little larger, a block 2.(5k + d) together with its 0.3^k"""
    R = [list(x) for x in R]
    for i in range(len(R) - 1, -1, -1):
        (z, c), n = R[i]
        if n > BIG:
            u = rnd.randrange(5040)
            R[i][1] = n + u
            if (z, c) == (0, 3) and i and R[i - 1][0][0] == 2 and R[i - 1][0][1] > BIG:
                R[i - 1][0] = 2, R[i - 1][0][1] + 5 * u
        elif c > BIG and not (i + 1 < len(R) and R[i + 1][1] > BIG):
            R[i][0] = z, c + 5 * rnd.randrange(1008)
    return R


def shrink_one(a):
    first, R, seed = a
    r, best = tape(first, nudge(R, random.Random(seed))), None
    for s in left_starts(r, lambda: r.n < 8000):
        if r.n > 1600:
            v = numbers(s.R)
            x = log10(max(v) / min(v)) + len(v) / 100
            if best is None or x > best[0]:
                best = x, s.cur[1], [list(y) for y in s.R]
    return best


def shrink(seed, rounds):
    rnd = random.Random(seed)
    beam = [(0, 7, narrow(10 ** 80 + rnd.randrange(10 ** 70), 0, 0))]
    big = lambda v: str(v) if v <= BIG else "10^%.1f" % log10(v)
    with Pool(4) as pool:
        for i in range(1, rounds + 1):
            jobs = [(f, R, rnd.random()) for _, f, R in beam for _ in range(800 // len(beam))]
            new = {}
            for x in pool.imap(shrink_one, jobs, chunksize=8):
                if x:
                    new.setdefault(" ".join([str(x[1])] + [f"{z}.{big(c)}" + (f"^{big(n)}" if n > 1 else "") for (z, c), n in x[2][::-1]]), x)
            top = sorted(new.items(), key=lambda t: -t[1][0])[:16]
            beam = [x for _, x in top]
            print(f"round {i}: largest/smallest 10^{top[0][1][0] - len(numbers(top[0][1][2])) / 100:.1f}, {len(numbers(top[0][1][2]))} numbers:", top[0][0], flush=True)


if __name__ == "__main__":
    what, *a = sys.argv[1:] or ["help"]
    if what == "walk":
        walk(int(a[0]), float(a[1]))
    elif what == "remainders":
        remainders()
    elif what == "shrink":
        shrink(int(a[0]), int(a[1]))
    else:
        print(__doc__)
