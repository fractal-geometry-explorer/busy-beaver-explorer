#!/usr/bin/env python3
"""The map on lists for 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD, and its checks.

A state is (l, n, j, k, seps, tail):
  left of the head   0^inf, one block per p in l, one block for n, then 0001 (001)^j,
                     where the block of p is 0001 (001)^p, and 0 for p = -1
  head               state C on the first cell to the right
  right of it        the gaps 6^k, then for each (s, q) in seps the separator s (S: 3 1 6, T: 3 1^4 3^4)
                     and 6^q, then the tail (a: 3, b: 3 1^4 3^2), then 0^inf.
Gaps are distances between neighbouring 1s; the first one is one shorter because the head's sweep has begun.

  list_map.py cells N SEED   compare N random steps of the map with the machine, cell by cell
  list_map.py normal N SEED  check on N random normal states that the map keeps the normal form
  list_map.py small N        the same on every normal state with at most two numbers left, two separators, numbers < 3N
  list_map.py orbit SECONDS  start from the machine's own tape at step 5328, compare with the direct
                             run, then iterate and report the smallest last run met at n = -1
"""
import math
import random
import sys
import time
from collections import Counter
from itertools import product

TM = "1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD"
T = [[None if r[i] == "-" else (int(r[i]), 1 if r[i + 1] == "R" else -1, "ABCDEF".index(r[i + 2])) for i in (0, 3)]
     for r in TM.split("_")]
TAIL = {"a": [3], "b": [3, 1, 1, 1, 1, 3, 3]}
SEP = {"S": [3, 1, 6], "T": [3, 1, 1, 1, 1, 3, 3, 3, 3]}


class Rare(Exception):
    """n = -1 and the last run is 1 (tail b) or 2: the map below does not cover this case."""


def step(st):
    l, n, j, k, seps, tail = st
    if n == -2:  # only right after a pop of p = -1
        if k < 2:
            raise ValueError("n = -2 with k < 2")
        return (l, -1, 5, k - 2, seps, tail), "refill"
    if k > 0 and n >= 0:  # t single steps at once
        t = min(k, n + 1)
        return (l, n - t, j + 3 * t, k - t, seps, tail), "count"
    if k == 0 and seps:
        s, q = seps[0]
        return (l + [n], j, 2 if s == "S" else 5, q, seps[1:], tail), "push"
    if k == 0 or (k == 1 and not seps and tail == "a"):  # the last run is used up (k = 1: n = -1 here)
        if k == 1:
            j += 2
        else:
            if tail == "b":
                l, n, j = l + [n], j, 3
            else:
                j += 1
            j += 2 * (n + 1)
        p, l = (l[-1], l[:-1]) if l else (-1, l)
        return ((l, p - 1, 2, (j + 1) // 2, [], "a") if j % 2 else (l, p - 1, 2, (j - 2) // 2, [], "b")), "end"
    if k < 3:
        if seps:
            raise ValueError("k < 3 at n = -1 with a separator to the right")
        raise Rare(st)
    p, l = (l[-1], l[:-1]) if l else (-1, l)
    if j % 2 == 0:
        return (l, p - 1, 2, (j + 2) // 2, [("S", k - 3)] + seps, tail), "pop S"
    return (l, p - 1, 2, (j - 1) // 2, [("T", k - 3)] + seps, tail), "pop T"


def normal(st):
    """Every p and j are 2 mod 3; with a separator to the right, k is n + 1 mod 3 and every run
    but the last is 0 mod 3; with no separator to the right k is free. j = 2 with n = -1 needs k >= 3 and
    no separator to the right."""
    l, n, j, k, seps, tail = st
    if any(p % 3 != 2 for p in l) or j % 3 != 2 or j < 2:
        return False
    if n == -1 and j == 2 and (seps or k < 3):
        return False
    return not seps or ((k - n - 1) % 3 == 0 and all(q % 3 == 0 for _, q in seps[:-1]))


def cells(st):
    l, n, j, k, seps, tail = st
    left = "".join("0" if p == -1 else "0001" + "001" * p for p in l + [n]) + "0001" + "001" * j
    g = [6] * k
    for s, q in seps:
        g += SEP[s] + [6] * q
    g += TAIL[tail]
    return left.lstrip("0"), "".join("0" * (x - 1) + "1" for x in g)[1:]


def reaches(a, b, limit):
    """Steps the machine takes from the tape of a to the tape of b (None if not within the limit)."""
    (la, ra), (lb, rb) = cells(a), cells(b)
    pad = len(la) + len(ra) + len(lb) + len(rb) + 100
    t = [0] * pad + [int(c) for c in la + ra] + [0] * pad
    p, q = pad + len(la), 2
    lb_ = [int(c) for c in lb]
    rb_ = [int(c) for c in rb]
    for s in range(limit):
        if s and q == 2 and t[p] == 0 and t[p - len(lb_):p] == lb_ and t[p:p + len(rb_)] == rb_ \
                and not any(t[p + len(rb_):]) and not any(t[:p - len(lb_)]):
            return s
        x = T[q][t[p]]
        if x is None:
            return None
        t[p], d, q = x
        p += d
    return None


def advance(st):
    """One step of the map, with the refill joined to the pop before it."""
    st, r = step(st)
    if st[1] == -2:
        st, r2 = step(st)
        r += " + " + r2
    return st, r


def rand_state(big, normal_only):
    r = random.randrange
    if normal_only:
        l = [3 * r(big) - 1 for _ in range(r(4))]
        n, j, ns = r(3 * big) - 1, 2 + 3 * r(big), r(3)
        k = (n + 1) % 3 + 3 * r(big) if ns else r(3 * big)
        if n == -1 and j == 2 and (ns or k < 3):
            j = 5
        seps = [(random.choice("ST"), 3 * r(big) if i < ns - 1 else r(3 * big)) for i in range(ns)]
    else:
        l = [r(big) - 1 for _ in range(r(4))]
        n, j, k = r(big) - 1, 2 + r(3 * big), r(2 * big)
        seps = [(random.choice("ST"), r(big)) for _ in range(r(3))]
    while l and l[0] == -1:
        l = l[1:]
    return l, n, j, k, seps, random.choice("ab")


def main():
    mode, x = sys.argv[1], float(sys.argv[2])
    if mode in ("cells", "normal"):
        random.seed(int(sys.argv[3]))
        ok, skipped = Counter(), 0
        for _ in range(int(x)):
            a = rand_state(5 if mode == "cells" else random.choice([2, 4, 10 ** 6]), mode == "normal")
            try:
                b, r = advance(a)
            except Rare:
                skipped += 1
                continue
            except ValueError:
                assert mode == "cells", a  # cannot happen from a normal state
                skipped += 1
                continue
            if mode == "cells":
                assert reaches(a, b, 100000), (a, b, r)
            else:
                assert normal(a) and normal(b), (a, b, r)
            ok[r] += 1
        print(mode, "checked", sum(ok.values()), dict(ok), "skipped", skipped)
        return
    if mode == "small":
        m = int(x)
        ok, rare = 0, Counter()
        ps, free = [3 * i - 1 for i in range(m)], range(3 * m)
        lefts = [[]] + [[p] for p in ps[1:]] + [[p, q] for p in ps[1:] for q in ps]
        rights = [[]] + [[(s, q)] for s in "ST" for q in free] + \
                 [[(s, q), (u, v)] for s in "ST" for u in "ST" for q in range(0, 3 * m, 3) for v in free]
        for l, n, j, k, seps, tail in product(lefts, range(-1, 3 * m - 1), range(2, 3 * m + 2, 3), free, rights, "ab"):
            a = (l, n, j, k, seps, tail)
            if not normal(a):
                continue
            try:
                b, r = advance(a)
            except Rare:
                assert n == -1 and not seps and (k == 2 or (k == 1 and tail == "b")), a
                rare[k, tail] += 1
                continue
            assert normal(b), (a, b, r)
            ok += 1
        print("small states that stay normal:", ok, " rare case (k, tail):", dict(rare))
        return
    st = ([], 0, 20, 0, [], "b")
    # the machine's own run reaches this tape, and each later state of the map, in order
    t, p, q, s = [0] * 40000, 20000, 0, 0
    lo = hi = p
    a, done, first = st, 0, None
    while done < 60:
        la, ra = cells(a)
        while True:
            if q == 2 and p - lo == len(la) and hi - p + 1 == len(ra) and t[lo:p] == [int(c) for c in la] \
                    and t[p:hi + 1] == [int(c) for c in ra]:
                break
            t[p], d, q = T[q][t[p]]
            p += d
            s += 1
            lo, hi = min(lo, p), max(hi, p)
            while lo < p and not t[lo]:
                lo += 1
            while hi > p and not t[hi]:
                hi -= 1
            assert s < 10 ** 8
        first = first if first is not None else s
        done += 1
        a, _ = advance(a)
    print(f"direct run: reaches the start at step {first} and the next {done - 1} states in order, by step {s}")
    t0, m, kinds, last = time.time(), 0, Counter(), []
    while time.time() - t0 < x:
        l, n, j, k, seps, tail = st
        if n == -1 and k > 0 and not seps:
            size = 3 * (sum(l) + j) + 6 * k
            last.append((size.bit_length(), k.bit_length(), k if k < 1000 else None))
        st, r = step(st)
        kinds[r] += 1
        m += 1
    l, n, j, k, seps, tail = st
    size = 3 * (sum(l) + n + j) + 6 * (k + sum(q for _, q in seps))
    print(f"map: {m} steps, tape about 10^{size.bit_length() * math.log10(2):.0f} cells", dict(kinds))
    print("last run met at n = -1:", len(last), "times; smallest", min(v for _, _, v in last if v is not None),
          "; smallest once the tape is over 2^40 cells: 2^%d" % (min(b for a, b, _ in last if a > 40) - 1),
          "; most bits below the tape size:", max(a - b for a, b, _ in last))


if __name__ == "__main__":
    main()
