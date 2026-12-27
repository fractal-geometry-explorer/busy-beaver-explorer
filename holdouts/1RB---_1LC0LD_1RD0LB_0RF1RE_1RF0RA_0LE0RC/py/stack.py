#!/usr/bin/env python3
"""The table 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC as a stack of runs: the rules of lean/Stack.lean in Python.

  stack.py check N     N random states: the rules against the machine, cell by cell
  stack.py start       the first stages of the two holdouts with this table, found on their tapes
  stack.py run S       both holdouts by the rules alone, S seconds each: ways back, depth, smallest margins
  stack.py trains N    the first N rules against the map of trains (next in lean/Trains.lean of the sister), trip by trip
  stack.py none N      N random small states for which a rule has no answer: what the machine does from there
"""
import random
import re
import sys
import time
from collections import deque

M = "1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC"
T = [[None if r[i + 2] == "-" else (int(r[i]), 1 if r[i + 1] == "R" else -1, ord(r[i + 2]) - 65) for i in (0, 3)]
     for r in M.split("_")]
MARK = {"a": "01" * 7 + "101111", "b": "01" * 7 + "1010", "c": "011011"}
HOLDOUTS = [("1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC", 0, 21931, "111", "9b 4c 1b 12c", 12, 3, [1]),
            ("1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB", 2, 14025,
             "11101110111011101110101010101010110100111011101110110110111010101010101011011010101010101101111",
             "1b 4c 1b", 6, 3, [1])]


def levels(s):
    return [(int(w[:-1]), w[-1]) for w in s.split()]


# ---- the rules; levels are listed from the left, the innermost one last

def bump(k, l):
    return l[:-1] + [l[-1] + k] if l else l


def first(x, y, l):
    return y + 2 * x if l else y + 3 * x


def rule(s):
    if s[0] == "up":
        _, lv, x, y, l = s
        if not lv:
            return None
        lv, (n, m) = lv[:-1], lv[-1]
        if m == "a":
            return "up", lv, n, 7, [first(x + 1, y, l) - 1] + bump(x + 1, l)
        f = first(x, y, l)
        if m == "c":
            return "up", lv, n, 1, [f] + bump(x, l)
        return ("dn", lv + [(n, "a")], 0, f - 2, bump(x, l)) if f >= 2 else None
    _, lv, k, e, l = s
    k += e // 2
    if l:
        if e % 2 == 0:
            return "dn", lv + [(k, "c")], 0, l[0] - 1, l[1:]
        return ("dn", lv + [(k - 2, "b")], 0, l[0] - 2, l[1:]) if k >= 2 and l[0] >= 2 else None
    if e % 2:
        return "up", lv, k + 1, 2, []
    return ("up", lv, k - 1, 3, [1]) if k else None


# ---- the machine

def cells(s):
    """tape up to the head, tape from the head on, state"""
    _, lv, x, y, l = s
    stk = "".join("0111" * n + MARK[m] for n, m in lv) + "0111" * x
    lst = "1011".join("01" * b for b in [y] + l)
    return (stk + lst, "", 1) if s[0] == "up" else (stk + "01", "1" + lst, 3)


def reaches(s, goal, limit):
    """steps until the tape is exactly `goal`; None if it halts, leaves the levels or takes more than `limit` steps"""
    a, b, q = cells(s)
    ga, gb, gq = cells(goal)
    off, size = 40, 40 + len(a + b) + 2 * limit // 20 + 200
    t = [0] * off + [int(c) for c in a + b] + [0] * size
    g = [0] * off + [int(c) for c in ga + gb]
    p, gp = off + len(a), off + len(ga)
    for n in range(limit):
        if p == gp and q == gq and t[:len(g)] == g and not any(t[len(g):len(g) + 60]):
            return n
        r = T[q][t[p]]
        if r is None or p < 5:
            return None
        t[p] = r[0]
        p += r[1]
        q = r[2]
    return None


def rand(big):
    pick = random.randint
    if random.random() < 0.5:
        return ("up", [(pick(0, 6), random.choice("abc")) for _ in range(pick(1, 3))], pick(0, 5), pick(1, 9),
                [pick(1, big) for _ in range(pick(0, 3))])
    return ("dn", [(pick(0, 3), random.choice("abc")) for _ in range(pick(0, 2))], pick(0, 4), pick(0, 14),
            [pick(1, big) for _ in range(pick(0, 3))])


def check(n):
    random.seed(1)
    good = none = 0
    for _ in range(n):
        s = rand(12)
        r = rule(s)
        if r is None:
            none += 1
            continue
        u = reaches(s, r, 60000)
        assert u is not None, (s, r)
        assert len(r[1]) + 1 <= len(s[1]) + 2 * u
        good += 1
    print(f"{good} rules agree with the machine cell by cell, {none} states without an answer")


def none(n):
    random.seed(2)
    out = {"halts": 0, "no halt in 2*10^5 steps": 0}
    ex = []
    while n:
        s = rand(8)
        if (s[0] == "up" and not s[1]) or rule(s) is not None:
            continue
        n -= 1
        a, b, q = cells(s)
        t = [0] * 3000 + [int(c) for c in a + b] + [0] * 6000
        p, k = 3000 + len(a), 0
        while k < 200000 and T[q][t[p]]:
            r = T[q][t[p]]
            t[p] = r[0]
            p += r[1]
            q = r[2]
            k += 1
        if T[q][t[p]] is None:
            out["halts"] += 1
            ex.append((k, s))
        else:
            out["no halt in 2*10^5 steps"] += 1
    print(out, "for example", sorted(ex, key=lambda e: len(str(e)))[:3])


def start():
    for name, q, steps, pre, lv, x, y, l in HOLDOUTS:
        t = [0] * 4000
        p = lo = 2000
        for _ in range(steps):
            r = T[q][t[p]]
            t[p] = r[0]
            p += r[1]
            q = r[2]
            lo = min(lo, p)
        a = pre + cells(("up", levels(lv), x, y, l))[0]
        assert q == 1 and "".join(map(str, t[lo:p])) == a and not any(t[p:])
        print(name, "step", steps, "levels", lv, "|", x, y, l)


def word(tape):
    """a tape that ends at the head, cut into the segments [marker, cars 1110, rows 10] of the sister's train_map.py"""
    g, i = [["o", 0, 0]], 0
    while i < len(tape) - 1:
        for k, w in (("m", "110110"), ("a", "11011110"), ("b", "110100"), ("T", "1110"), ("s", "10")):
            if tape.startswith(w, i):
                break
        else:
            raise ValueError(tape[i:i + 20])
        i += len(w)
        if k == "T":
            assert g[-1][2] == 0
            g[-1][1] += 1
        elif k == "s":
            g[-1][2] += 1
        else:
            g.append([k, 0, 0])
    assert tape[i:] == "1"
    return g


def trains(n):
    import os
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB/py"))
    import train_map
    for (name, _, _, pre, lv, x, y, l), key in zip(HOLDOUTS, "EA"):
        s = ("up", levels(lv), x, y, l)
        g = word(pre + cells(s)[0])
        assert g == train_map.START[key]
        trips = 0
        for _ in range(n):
            s = rule(s)
            while s[0] == "dn":
                s = rule(s)
            goal = word(pre + cells(s)[0])
            stack = goal[len(goal) - 1 - len(s[4]) - len(s[1]):]         # the levels, then the last run, then the list
            assert all(p[1:] == [q[0] + (p[0] == "o"), 0 if q[1] == "c" else 6] for p, q in zip(stack, s[1]))
            while g != goal:
                train_map.trip(g)
                trips += 1
                assert trips < 10**6
        print(name, n, "stages with the head at the right end, all met by the map of trains, in", trips, "trips")


def run(seconds):
    """The rules with the lists changed in place."""
    for name, _, _, _, lv, x, y, l in HOLDOUTS:
        lv, l = levels(lv), deque(l)
        t0 = time.time()
        back = 0          # ways back so far
        low = []          # (way back, depth) for the depths that the stack never goes below again
        small = 0         # last way back with a list entry or a run below 7
        nxt = 1000
        far = 0           # longest list of 01 runs at a marker b, from way back 100 on
        while time.time() - t0 < seconds:
            if not lv:
                print(name, "the stack is empty after", back)
                break
            n, m = lv.pop()
            while low and low[-1][1] > len(lv):
                low.pop()
            if m == "a":
                f = first(x + 1, y, l) - 1
                if l:
                    l[-1] += x + 1
                l.appendleft(f)
                x, y = n, 7
                continue
            f = first(x, y, l)
            if l:
                l[-1] += x
            if m == "c":
                l.appendleft(f)
                x, y = n, 1
                continue
            if back >= 100:
                far = max(far, len(l))
            low.append((back, len(lv)))
            lv.append((n, "a"))
            back += 1
            if f < 2:
                print(name, "no answer at", back)
                break
            k, e, ok = 0, f - 2, True
            while l:
                k += e // 2
                b = l.popleft()
                if e % 2 == 0:
                    lv.append((k, "c"))
                    e = b - 1
                else:
                    if k < 2 or b < 2:
                        ok = False
                        break
                    lv.append((k - 2, "b"))
                    e = b - 2
                if lv[-1][0] < 7:
                    small = back
                k = 0
            k += e // 2
            if not ok or (e % 2 == 0 and k == 0):
                print(name, "no answer at", back)
                break
            x, y = (k + 1, 2) if e % 2 else (k - 1, 3)
            if e % 2 == 0:
                l.append(1)
            if back == nxt:
                print(name, "ways back", back, "depth", len(lv), "last run has", x.bit_length(), "bits; last new run below 7 at way back",
                      small, flush=True)
                nxt *= 10
        print(name, "ways back", back, "depth", len(lv), "last run", x.bit_length(), "bits; last new run below 7 at way back", small)
        print("   longest list at a marker b from way back 100 on:", far, " share of markers b:",
              round(sum(m == "b" for _, m in lv) / max(1, len(lv)), 3))
        print("   the lowest level that a way back starts from, after way back (at least):",
              [next(((b, d) for b, d in low if b >= v), None) for v in (10, 100, 1000, 10000, 100000)])


if __name__ == "__main__":
    cmd = sys.argv[1:] or ["start"]
    if cmd[0] == "check":
        check(int(cmd[1]))
    elif cmd[0] == "none":
        none(int(cmd[1]))
    elif cmd[0] == "trains":
        trains(int(cmd[1]))
    elif cmd[0] == "run":
        run(float(cmd[1]))
    else:
        start()
