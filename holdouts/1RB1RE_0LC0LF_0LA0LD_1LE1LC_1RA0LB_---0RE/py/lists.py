#!/usr/bin/env python3
"""The table 1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE as rules on two lists of numbers: `rule` of lean/Lists.lean in Python.

  lists.py check N      N random tapes: every rule against the machine, cell by cell, halts included
  lists.py fast N       the big-number run against the plain rules, for N starts [s], []
  lists.py run S        both holdouts with big numbers, S seconds each
  lists.py starts N     the starts [1], [] to [N], []: where the pattern mod 3 of the two runs breaks, and what stands before that

S is the list of runs of 1s left of the head and V the list of runs of 10 from the head on, the entries next to the head LAST here.
"""
import random
import sys
import time

M = "1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE"
T = [[None if r[i + 2] == "-" else (int(r[i]), 1 if r[i + 1] == "R" else -1, ord(r[i + 2]) - 65) for i in (0, 3)]
     for r in M.split("_")]


class Halt(Exception):
    pass


def pop(a):
    return a.pop() if a else 0


def rule(q, S, V):
    """One rule of Lists.lean, in place; returns the new letter B or C."""
    if q == "B":
        k = pop(V)
        if k == 0:
            return "C"
        m = pop(S)
        if m == 0:
            raise Halt
        S += [m - 1, 2]
        V.append(k - 1)
        return "B"
    r, r2 = pop(S), pop(S)
    if r % 2 == 0:
        if r2:
            S.append(r + r2 + 2)
        else:
            S.append(pop(S) + 1)
            V += [r // 2, 0]
        return "B"
    if r2 == 0:
        S.append(pop(S) + r + 3)
    elif r2 == 1:
        V += [(r + 1) // 2, 0]
        return "C"
    elif r2 == 2:
        raise Halt
    else:
        S += [r2 - 3, 2]
        V.append((r + 1) // 2)
    return "B"


# ---- the machine

def tape(q, S, V, size):
    """cells, head"""
    left = "".join("0" + "1" * r for r in S)
    right = "".join("10" * k + "0" for k in reversed(V))
    if q == "C":
        right = "0" + right
    t = [0] * size + [int(c) for c in left + right] + [0] * size
    return t, size + len(left) - (q == "C")


def check(n):
    random.seed(1)
    rules = halts = 0
    for _ in range(n):
        S = [random.choice((0, 1, 1, 2, 3, 4, 5, 7, 10)) for _ in range(random.randint(0, 6))] + [random.randint(1, 9)]
        V = [random.choice((0, 0, 1, 1, 2, 3, 4)) for _ in range(random.randint(0, 6))]
        q = "B"
        t, p = tape(q, S, V, 3000)
        s = 1
        for _ in range(25):
            try:
                q = rule(q, S, V)
            except Halt:
                for _ in range(2000):
                    if T[s][t[p]] is None:
                        break
                    w, d, s = T[s][t[p]]
                    t[p] = w
                    p += d
                assert T[s][t[p]] is None
                halts += 1
                break
            g, gp = tape(q, S, V, 3000)
            a, b = "".join(map(str, g)).strip("0"), gp - (g.index(1) if 1 in g else gp)
            for _ in range(5000):
                w, d, s = T[s][t[p]]
                t[p] = w
                p += d
                if s == ord(q) - 65 and p - (t.index(1) if 1 in t else p) == b and "".join(map(str, t)).strip("0") == a:
                    break
            else:
                raise AssertionError((q, S, V))
            rules += 1
    print(f"{rules} rules on {n} random tapes agree with the machine cell by cell; {halts} of the tapes halt, all as the rules say")


# ---- big numbers: S and V in runs of equal entries

class Fast:
    """A stage B S V.  S holds [value, count]; V holds [k, z, count]: k, with a 0 on its head side if z = 1."""

    def __init__(self, s):
        self.S, self.V = [[s, 1]], []
        self.steps = 0                # a lower bound
        self.moves = self.eaten = self.even = self.broken = 0
        self.eaten2 = []
        self.levels, self.gap = 0, 10 ** 9      # from move 10^6 on: levels pushed on a run above 7, fewest 1s left under one (bits)
        self.big = 0                  # longest run of 1s at the times seen by run

    def ps(self, x, n=1):
        if n:
            if self.S and self.S[-1][0] == x:
                self.S[-1][1] += n
            else:
                self.S.append([x, n])

    def pops(self):
        if not self.S:
            return 0
        e = self.S[-1]
        e[1] -= 1
        if not e[1]:
            self.S.pop()
        return e[0]

    def pv(self, k, z, n=1):
        if n:
            if self.V and self.V[-1][:2] == [k, z]:
                self.V[-1][2] += n
            else:
                self.V.append([k, z, n])

    def push(self, m, k):
        """Counts for a level k that is pushed on the run m."""
        S = self.S
        if S and k > 1:
            self.broken += m % 3 != 2
            self.even += m % 2 and m > 1 and S[-1][0] % 2 == 0 and len(S) > 1
            if m > 7 and self.moves >= 10 ** 6:
                self.levels += 1
                self.gap = min(self.gap, S[-1][1].bit_length() if S[-1][0] == 1 else 0)

    def move(self):
        S, V = self.S, self.V
        self.moves += 1
        k = 0
        if len(V) == 2 and V[0] == [3, 0, 1] and V[1][:2] == [4, 0] and S[-1][0]:
            # the end of V is always 4, ..., 4, 3: n levels are pushed and all but the first are taken back at once
            n, m = V[1][2], self.pops()
            self.push(m, 4)
            self.ps(m - 1)
            self.ps(1)
            self.ps(7)
            V.pop()
            if n == 1:
                V[0][1] = 1
            else:
                self.pv(4, 0, n - 2)
                self.pv(4, 1)
            return
        if len(V) > 2 and len(S) == 1 and S[0] == [4, 1] and V[-2] == [1, 0, 1] and V[-3][:2] == [1, 1] and V[-1][1:] == [0, 1]:
            # S = 4 and V = k, 1, (0, 1)^n: this comes back with 3k + 2 for k and n - k for n, as often as n allows (j times)
            k, n = V[-1][0], V[-3][2]
            if 2 <= k <= n:
                j = max(1, int((n.bit_length() - k.bit_length() - 3) / 1.585))
                while (k + 1) * (3 ** (j + 1) - 1) // 2 - (j + 1) <= n:
                    j += 1
                c = 3 ** (j - 1) * (k + 1) - 3
                self.steps += 16 * c + 6 * c * (c - 1)
                V[-1][0] = 3 ** j * (k + 1) - 1
                V[-3][2] = n - (k + 1) * (3 ** j - 1) // 2 + j
                if not V[-3][2]:
                    del V[-3]
                return
        if V:
            k, z, n = V[-1]
            if z and k == 1 and S[-1][0] % 2 == 0 and S[-1][1] == 1 and len(S) > 1 and S[-2][0] == 1:
                # an even run eats c ones of the list with c pairs 0, 1
                c = min(n, S[-2][1])
                r = S.pop()[0]
                self.steps += 2 * c * r + 6 * c * (c - 1)
                for a in (S, V):
                    a[-1][-1] -= c
                    if not a[-1][-1]:
                        a.pop()
                self.ps(r + 6 * c)
                return
            if z and k == 1 and len(S) == 1 and S[0][1] == 1 and S[0][0] % 2:
                # an odd run with nothing left of it grows by 6 for every pair 0, 1
                self.steps += 2 * n * S[0][0] + 6 * n * (n - 1)
                S[0][0] += 6 * n
                V.pop()
                return
            V[-1][2] -= 1
            if not V[-1][2]:
                V.pop()
            if z:
                self.pv(k, 0)
                k = 0
        if k:
            m = self.pops()
            if m == 0:
                raise Halt
            self.push(m, k)
            self.ps(m - 1)
            self.ps(1, k - 1)
            self.ps(2)
        r = self.pops()
        while True:
            self.steps += r
            if r % 2 == 0:
                r2 = self.pops()
                if r2:
                    self.ps(r + r2 + 2)
                else:
                    self.ps(self.pops() + 1)
                    if r:
                        self.pv(r // 2, 1)
                    else:
                        V += [[0, 0, 1], [0, 0, 1]]
                return
            if S and S[-1][0] == 1:
                a = S.pop()[1]
                self.pv((r + 1) // 2, 1)
                self.pv(1, 1, (a - 1) // 2)
                r = 1 if a % 2 == 0 else self.pops()
                continue
            r2 = self.pops()
            if r2 == 2:
                raise Halt
            if r2 == 0:
                self.ps(self.pops() + r + 3)
                return
            self.eaten += 1
            if r2 % 3 == 2:
                self.eaten2.append((self.moves, r2.bit_length()))
            self.ps(r2 - 3)
            self.ps(2)
            self.pv((r + 1) // 2, 0)
            return

    def lists(self):
        S = [x for x, n in self.S for _ in range(n)]
        V = [y for k, z, n in self.V for _ in range(n) for y in ((k, 0) if z else (k,))]
        return S, V


def strip(a):
    i = 0
    while i < len(a) and a[i] == 0:
        i += 1
    return a[i:]


def fast(n):
    met = 0
    for s in range(1, n + 1):
        f, q, S, V = Fast(s), "B", [s], []
        for _ in range(400):
            f.move()
            goal = [strip(a) for a in f.lists()]
            q = rule(q, S, V)
            for _ in range(10 ** 6):
                if q == "B" and [strip(S), strip(V)] == goal:
                    break
                q = rule(q, S, V)
            else:
                raise AssertionError(s)
            met += 1
    print(f"{met} moves with big numbers from {n} starts are all met by the plain rules")


def digits(x):
    return int(x.bit_length() * 0.30103)


def run(seconds):
    for name, s in ((M, 1), ("1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA", 2)):
        f, t0 = Fast(s), time.time()
        while time.time() - t0 < seconds:
            for _ in range(1000):
                f.move()
            f.big = max([f.big] + [x for x, _ in f.S])
        print(name, "|", f.moves, "moves, no halt; more than 10^%d steps; longest run of 1s has %d digits" % (digits(f.steps), digits(f.big)))
        print("   levels pushed on a run that is not 2 mod 3:", f.broken, "| even run pushed on an even run:", f.even,
              "| runs eaten by 3:", f.eaten, "| of these 2 mod 3:", len(f.eaten2))
        if f.levels:
            print("   from move 10^6 on:", f.levels, "levels pushed on a run above 7; the number of ones left below it always had at least",
                  f.gap, "binary digits")


def contact(f):
    """Two runs above 1 side by side below the first run of S: (is the lower one the bottom run, lower, upper) or None."""
    S = f.S
    for i in range(len(S) - 2):
        if S[i][0] > 1 and S[i + 1][0] > 1:
            return i == 0, S[i][0], S[i + 1][0]
    return None


def starts(n):
    halts = two = first = 0
    ex, before = [], 0
    for s in range(1, n + 1):
        f, last, seen = Fast(s), None, False
        try:
            for _ in range(20000):
                f.move()
                last = contact(f) and (f.moves, contact(f)) or last
                if not seen and f.moves > 30 and any(x % 3 == 2 for x, _ in f.S[:-1]):
                    seen = True             # the pattern is broken: a run 2 mod 3 below the first run
                    first += 1
                    before += last is not None and f.moves - last[0] <= 4 and last[1][:2] == (True, 3) and last[1][2] % 2 == 0
        except Halt:
            halts += 1
        if f.eaten2:
            two += 1
            ex.append(s)
    print(f"{n} starts, 20000 moves each: {halts} halt; {first} get a run that is 2 mod 3 below the first run after move 30, "
          f"{before} of them at most 4 moves after an even run stood on the bottom run 3; {two} eat a run that is 2 mod 3, for example {ex[:6]}")
    for s in (1, 2):
        f, seen = Fast(s), []
        while f.moves < 10 ** 6:
            f.move()
            if contact(f):
                seen.append(f.moves)
        print(f"start {s}: runs above 1 side by side below the first run at the moves {seen} of the first 10^6")


if __name__ == "__main__":
    cmd, n = sys.argv[1:] or ("run", "20")
    {"check": check, "fast": fast, "starts": starts, "run": run}[cmd](int(n))
