#!/usr/bin/env python3
"""One row decides: the stack of runs (stack.py, lean/Stack.lean) seen row by row.

Row i has the value e_i that the last way back read there and the marker m_i left of it.  All rows except the last one follow a fixed
pattern of odd and even values; only the last one is an open calculation.

  rows.py check N       N ways back of both holdouts: the change of every inner row and the last row against the rules of stack.py
  rows.py program N     c/rows.cpp against the rules of stack.py: the whole stack after N ways back (values modulo 2^61 - 1)
  rows.py pattern D     the pattern of visits for every choice of old markers, D rows deep: fewest visits of the last row
  rows.py halts         a stack with a last row of 4 from which the machine halts
"""
import os
import subprocess
import sys
import tempfile

import stack

HERE = os.path.dirname(os.path.abspath(__file__))


def start(h):
    _, _, _, _, lv, x, y, l = stack.HOLDOUTS[h]
    return "up", stack.levels(lv), x, y, l


def way_back(s):
    """The rules up to the next right end: (row the head turns at, values read on the way back, state)"""
    while s[0] == "up":
        s = stack.rule(s)
    base, vals = len(s[1]), []
    while s[0] == "dn":
        vals.append(s[3])
        s = stack.rule(s)
    return base, vals, s


def rows(s):
    """values and markers of the stack at a right end, just after a way back"""
    _, lv, x, y, l = s
    e = [2 * n if m == "c" else 2 * n + 5 for n, m in lv]
    m = ["-"] + [k for _, k in lv]
    if y == 2:
        return e + [2 * x - 1], m
    assert (y, l) == (3, [1])
    return e + [2 * x + 2], m


def step(e, m):
    """one way back by the row rules, in place; returns the row that the head turns at"""
    n = len(e) - 1
    j = max(i for i in range(len(m)) if m[i] == "b")
    if e[n] % 2:
        z = (3 * e[n] + 7) // 2 + 2 * (m[n] == "a")
    else:
        assert e[n] >= 6
        z = e[n] // 2 + (m[n] == "a")
    z += sum((e[i] // 2 if e[i] % 2 == 0 else (e[i] - 5) // 2) + (m[i] == "a") for i in range(j, n))
    if e[n] % 2 == 0:
        e.append(None)
        m.append("c")
    e[-1] = None
    prev = None
    for i in range(j, len(e)):
        take = 1 if prev == 0 else 2
        if i == len(e) - 1:
            e[i] = z - take
        else:
            e[i] += 1 + e[i] % 2 + (m[i] == "a") - take
        m[i] = "a" if prev is None else "bc"[1 - prev]
        prev = e[i] % 2
    return j


def check(n):
    for h in 0, 1:
        s = start(h)
        e, m = rows(s)
        inner = 0
        for _ in range(n):
            old = dict(enumerate(zip(e, m)))
            j = step(e, m)
            base, vals, s = way_back(s)
            assert j == base and vals == e[j:] and rows(s) == (e, m)
            for i in range(j, len(e) - 1):                  # the pattern: the new parity comes from the old marker and the row before
                if i == j:
                    want = 1
                elif e[i - 1] % 2:
                    want = int(old[i][1] == "c")
                else:
                    want = int(old[i][1] == "a")
                if i in old:
                    assert e[i] % 2 == want
                    inner += 1
        print(stack.HOLDOUTS[h][0], n, "ways back agree with the rules;", inner, "changes of inner rows, all with the parity of the pattern")


def digest(e, m, keep=256):
    p, h = 2**61 - 1, 0
    d = max(0, len(e) - keep)
    for x, k in list(zip(e, m))[d:]:
        h = (h * 1000003 + x % p + ord(k)) % p
    return f"{len(e)} {d} {e[-1].bit_length()} {h}"


def program(n):
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "rows")
        subprocess.run(["g++", "-O3", "-march=native", "-o", exe, os.path.join(HERE, "../c/rows.cpp")], check=True)
        for h, key in enumerate(("99408", "79385")):
            s = start(h)
            for _ in range(n):
                _, _, s = way_back(s)
            e, m = rows(s)
            got = subprocess.run([exe, key, str(n), "check"], capture_output=True, text=True).stdout.strip()
            assert got == digest(e, m), (got, digest(e, m))
            print(stack.HOLDOUTS[h][0], n, "ways back:", got.split()[0], "rows, last row", got.split()[2], "bits, program and rules agree")


def visits(w, m):
    """values (1 odd, 0 even) read in a row, from those read in the row before it; m: the old marker between them"""
    out = []
    for p in w:
        if p:
            out += [int(m == "c"), 1]                       # read after the row before it, then as the first row
            m = "a"
        else:
            out.append(int(m == "a"))
            m = "c"
    return out


def pattern(depth):
    level = {(1,)}
    fewest = []
    for _ in range(depth):
        level = {tuple(visits(w, m)) for w in level for m in "ac"}
        assert all(w[-1] == 1 and (0, 0) not in zip(w, w[1:]) for w in level)
        fewest.append(min(map(len, level)))
    print("fewest visits, 1, 2, ... rows further on:", fewest)


def halts():
    """found among 1,200 random stacks whose last row was 2 or 4 before a marker b (2 of 600 with a 4 halted, none with a 2)"""
    lv = [(12, "b"), (7, "b"), (7, "b"), (16, "a"), (13, "c"), (16, "b"), (14, "c"), (13, "b"), (5, "c"), (6, "b")]
    a, b, q = stack.cells(("dn", lv, 0, 4, []))
    t = bytearray(1000) + bytearray(map(int, a + b)) + bytearray(40000)
    p, k = 1000 + len(a), 0
    while stack.T[q][t[p]]:
        t[p], d, q = stack.T[q][t[p]]
        p += d
        k += 1
        assert p >= 1000 and k < 10**7
    print("last row 4 behind the levels", *(f"{n}{m}" for n, m in lv), "- halts after", k, "steps")


if __name__ == "__main__":
    {"check": check, "program": program, "pattern": pattern, "halts": halts}[sys.argv[1]](*map(int, sys.argv[2:]))
