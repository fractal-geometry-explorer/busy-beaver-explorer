#!/usr/bin/env python3
"""1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB as a map on a list of block sizes.

A list state is (m, b, L, cur, R):
  L    numbers a, last one nearest the head; a stands for the cells 0 1^(a+1)
  b    a block 1^b between L and the head (m = C has one more 0 after it)
  cur  a pair (z, c) or None: the cells 0^z 1^(c+3) right of the head
  R    pairs (z, c), last one nearest the head; a pair stands for 0 0^z 1^(c+3)
  m    D: state D moving right, C: state C moving right, F: state F moving left, L: state C moving left
The rules are those of DeepMind's Lean file (see OUTSIDE.md), rewritten.

  list_map.py tape N      the first N list states occur, in order, cell by cell, in the machine's own run
  list_map.py jumps N     the run with cycle jumps visits only states of the plain list run, in order (N plain steps)
  list_map.py halt        which leftmost blocks halt, and that no other rule can halt
  list_map.py far SEC     run with cycle jumps from blank tape and list the situations at the left end
"""
import sys, time
from collections import Counter

TM = "1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB"


class Halt(Exception):
    pass


class St:
    def __init__(s, m="D", b=1, L=((0, 1),), cur=None, R=()):
        s.m, s.b, s.cur = m, b, cur
        s.L = [list(x) for x in L]  # runs [a, count]
        s.R = [list(x) for x in R]  # runs [(z, c), count]

    @staticmethod
    def push(T, x):
        if T and T[-1][0] == x:
            T[-1][1] += 1
        else:
            T.append([x, 1])

    @staticmethod
    def pop(T):
        if not T:
            return None
        x = T[-1][0]
        T[-1][1] -= 1
        if not T[-1][1]:
            T.pop()
        return x

    def pull(s):
        x = s.pop(s.R)
        s.cur = None if x is None else (x[0] + 1, x[1])

    def key(s):
        return s.m, s.b, s.cur, s.L, s.R

    def __str__(s):
        f = lambda T: " ".join((f"{x[0]}.{x[1]}" if isinstance(x, tuple) else str(x)) + (f"^{n}" if n > 1 else "")
                               for x, n in T)
        return f"[{f(s.L)}] {s.m}{s.b} {s.cur} [{f(s.R[::-1])}]"


def step(s):
    m, b, cur = s.m, s.b, s.cur
    if m == "C":
        if cur and cur[0] == 0:
            s.b = b + cur[1] + 3
            s.pull()
        else:
            s.push(s.L, b - 1)
            s.m, s.b = "D", 1
            if cur:
                s.cur = (cur[0] - 1, cur[1])
    elif m == "D":
        if cur is None or cur[0] >= 3:
            assert b == 1
            a = s.pop(s.L)
            if a is None:
                raise Halt("D")
            if cur:
                s.push(s.R, (cur[0] - 3, cur[1]))
            s.m, s.b, s.cur = "F", a + 1, (0, 1)
        elif cur[0] == 0:
            s.m, s.b = "C", b + cur[1] + 2
            s.pull()
        elif cur[0] == 1:
            assert cur[1] > 0
            s.m, s.b, s.cur = "L", b + 1, (1, cur[1] - 1)
        else:
            s.m, s.b, s.cur = "F", b + 1, (0, cur[1] + 1)
    elif m == "F":
        c = cur[1]
        if b >= 3:
            s.m, s.b, s.cur = "L", b - 3, (1, c + 2)
            return
        a = s.pop(s.L)
        if b == 2:
            if a is None:
                raise Halt("F")
            s.b, s.cur = a + 1, (0, c + 3)
        else:
            s.m = "C"
            if a is not None:
                s.b, s.cur = a + 1, (0, c + 1)
    else:
        z, c = cur
        if b >= 3:
            s.m, s.b, s.cur = "C", b - 2, (z + 1, c)
            return
        a = s.pop(s.L)
        s.m, s.b = "DCL"[b], 1 if a is None else a + 2
        if b == 2:
            s.cur = (z + 2, c)


# ---- against the machine ----
def tape(s):
    left = "".join(("1" * (a + 1) + "0") * n for a, n in s.L) + "1" * s.b + ("0" if s.m == "C" else "")
    right = ""
    if s.cur:
        right = "0" * s.cur[0] + "1" * (s.cur[1] + 3)
        right += "".join(("0" * (z + 1) + "1" * (c + 3)) * n for (z, c), n in s.R[::-1])
    if s.m in "DC":
        return left.lstrip("0"), (right or "0")[0], right[1:].rstrip("0"), {"D": 3, "C": 2}[s.m]
    return left[:-1].lstrip("0"), left[-1:] or "0", right.rstrip("0"), {"F": 5, "L": 2}[s.m]


def check_tape(n):
    delta = {(q, r): None if t[0] == "-" else (int(t[0]), t[1] == "R", "ABCDEF".index(t[2]))
             for q, row in enumerate(TM.split("_")) for r, t in enumerate((row[:3], row[3:]))}
    s, L, R, h, q, t = St(), [], [], 0, 0, 0
    for i in range(n):
        want, k = tape(s), 0
        while not (q == want[3] and h == int(want[1]) and "".join(map(str, L)).lstrip("0") == want[0]
                   and "".join(map(str, R[::-1])).rstrip("0") == want[2]):
            w, right, q = delta[q, h]
            if right:
                L.append(w)
                h = R.pop() if R else 0
            else:
                R.append(w)
                h = L.pop() if L else 0
            t, k = t + 1, k + 1
            assert k < 10 ** 5, (i, str(s))
        step(s)
    print(f"{n} list states found in order in the machine's run, the last at machine step {t}")


# ---- cycle jumps ----
BIG = 24


def mask(v):
    return "#" if v >= BIG else v


class Run:
    """The list run. When the same shape comes back (numbers >= BIG masked) with the same change twice, the cycle is
    repeated while every number stays large. The jumps are tested by `jumps`, not proved."""

    def __init__(r, s=None, jumps=True):
        r.s, r.h, r.seen, r.n, r.jumped, r.jumps = s or St(), [], {}, 0, 0, jumps

    def one(r):
        s = r.s
        if r.jumps and s.m == "D" and (s.cur is None or s.cur[0] >= 2):
            r.shape()
        step(s)
        r.n += 1
        if not r.jumps:
            return
        L, R, c = s.L, s.R, s.cur
        k = (len(L), len(R), s.m, mask(s.b), c and (c[0], mask(c[1])), L[-1][0] if L else None,
             R[-1][0] if R else None)
        v = [s.b, c[1] if c else 0, L[-1][1] if L else 0, R[-1][1] if R else 0]
        for hk, hv in reversed(r.h):  # a short cycle on the top runs only
            if hk[0] < k[0] or hk[1] < k[1]:
                break
            if hk == k:
                d = [x - y for x, y in zip(v, hv)]
                t = [(v[j] - (BIG if j < 2 else 3)) // -d[j] for j in range(4) if d[j] < 0]
                if t and min(t) > 0:
                    w = [x + min(t) * y for x, y in zip(v, d)]
                    s.b = w[0]
                    if c:
                        s.cur = (c[0], w[1])
                    if L:
                        L[-1][1] = w[2]
                    if R:
                        R[-1][1] = w[3]
                    r.h = []
                    return
                break
        r.h.append((k, v))
        del r.h[:-14]

    def shape(r):
        s = r.s
        v, k = [s.b], [s.m]
        if s.cur:
            k.append(s.cur[0])
            v.append(s.cur[1])
        for a, n in s.L:
            v += [a, n]
        k.append("|")
        for (z, c), n in s.R:
            k.append(z)
            v += [c, n]
        k = tuple(k), tuple(map(mask, v))
        old = r.seen.get(k)
        if old is None:
            if len(r.seen) > 400:
                r.seen.clear()
            r.seen[k] = v, None
            return
        d = [x - y for x, y in zip(v, old[0])]
        t = [(x - BIG - 10) // -y for x, y in zip(v, d) if y < 0]
        if d != old[1] or not t or min(t) <= 0:
            r.seen[k] = v, d
            return
        it = iter([x + min(t) * y for x, y in zip(v, d)])
        s.b = next(it)
        if s.cur:
            s.cur = (s.cur[0], next(it))
        s.L = [[next(it), next(it)] for _ in s.L]
        s.R = [[(z, next(it)), next(it)] for (z, _), _ in s.R]
        r.seen, r.h, r.jumped = {}, [], r.jumped + 1


def check_jumps(n):
    fast, plain, i, ok = Run(), St(), 0, 0
    while True:
        fast.one()
        while plain.key() != fast.s.key():
            step(plain)
            i += 1
            if i > n:
                print(f"{ok} states of the run with jumps ({fast.jumped} long jumps) found in order in {n} plain list steps")
                return
        ok, last = fast.n, i


def halts():
    """A lone leftmost block, moving left: from (m, b, z) with L empty, follow it until the head has turned right for
    good (state C or D with b = 1, block gone) or the machine halts."""
    out = {}
    for m, z in (("F", 0), ("L", 1), ("L", 2), ("L", 3), ("L", 5)):
        bad = []
        for b in range(1, 400):
            s = St(m, b, (), (z, 50), (((1, 9), 1),))
            try:
                while s.L or not (s.m in "CD" and s.b == 1 or s.m == "F" and s.b == 1):
                    step(s)
                    if not s.L and s.m in "FL" and s.b >= b and s.b > 2:
                        break
            except Halt:
                bad.append(b)
        out[m, z] = bad
        print(f"moving left in {m}, z = {z}: halts for b = {bad[:4]}..., all of them b mod 6 =", sorted({x % 6 for x in bad}),
              "and every such b:", bad == [x for x in range(1, 400) if x % 6 == bad[0] % 6])


def far(sec):
    r, t, ends, nx = Run(), time.time(), Counter(), 10 ** 5
    while time.time() - t < sec:
        s = r.s
        if not s.L:
            ends[s.m, s.b, min(s.cur[0], 3) if s.cur else None] += 1
        r.one()
        if r.n >= nx or time.time() - t >= sec:
            nx *= 2
            cells = s.b + sum((a + 2) * n for a, n in s.L) + sum((x[0] + x[1] + 4) * n for x, n in s.R)
            print(f"list step {r.n}, {r.jumped} long jumps, about 10^{len(str(cells)) - 1} cells, no halt")
    print("situations with no block left of the head (state, b, z; z = 3 means 3 or more):")
    print("  " + ", ".join(f"{m}{b}/{z}: {c}" for (m, b, z), c in sorted(ends.items(), key=str)))
    print(len([k for k in ends if k[2] is not None]), "kinds")


if __name__ == "__main__":
    what, *a = sys.argv[1:] or ["help"]
    {"tape": lambda: check_tape(int(a[0])), "jumps": lambda: check_jumps(int(a[0])), "halt": halts,
     "far": lambda: far(float(a[0]))}.get(what, lambda: print(__doc__))()
