#!/usr/bin/env python3
"""The run of 1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA--- as a map on a list of gaps, with whole cycles done at once.

    python3 py/gapcycles.py check          every rule of a pass against the machine, on all short lists (30 s)
    python3 py/gapcycles.py direct A|B     the jumps against the direct run (4 million steps)
    python3 py/gapcycles.py run A|B SEC    the fast run, which finds its cycles on the way

Start A is this machine, start B is 1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC--- (the same table started in state B).
A visit is a new cell at the left end, reached in state A, with the first 1 two cells away; the list holds the gaps between the ones
behind it.  Lists are run-length coded, [gap, how many], with the nearest gap last.  The proofs are in lean/GapPass.lean and
lean/FastPass.lean; this program is the quick way to try things.
"""
import itertools
import sys
import time

sys.setrecursionlimit(10 ** 6)
TABLE = "1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---"
DELTA = {}
for _q, _s in zip("ABCDEF", TABLE.split("_")):
    for _b in (0, 1):
        _t = _s[3 * _b:3 * _b + 3]
        DELTA[_q, _b] = None if "-" in _t else (int(_t[0]), 1 if _t[1] == "R" else -1, _t[2])
HOLE = -1            # the entry [HOLE, n] stands for an unknown rest of the list that has taken n passes
BIG = 1 << 200       # the run of gaps 3 in front of the hole while a cycle is measured
FRONT = 24           # the front part of a cycle has at most this many entries
START = {"A": [1], "B": []}


class Halt(Exception):
    """The machine halts."""


class Unknown(Exception):
    """The pass needs to know what is behind the hole."""


# ---- the machine -------------------------------------------------------------------------------------------------------------------

def visits(tape, state, limit):
    """Yield (step, gaps) at every visit of the direct run; raises Halt."""
    head = low = 0
    for n in range(1, limit + 1):
        rule = DELTA[state, tape.get(head, 0)]
        if rule is None:
            raise Halt
        tape[head], move, state = rule
        head += move
        if head < low:
            low = head
            if state == "A":
                ones = sorted(p for p, v in tape.items() if v)
                if ones[0] - head == 2:
                    yield n, [b - a - 1 for a, b in zip(ones, ones[1:])]


def machine_pass(gaps):
    tape, p = {2: 1}, 2
    for g in gaps:
        p += g + 1
        tape[p] = 1
    return next(visits(tape, "A", 10 ** 6))[1]


# ---- one pass ----------------------------------------------------------------------------------------------------------------------

def push(L, gap, n):
    if n > 0:
        if L and L[-1][0] == gap:
            L[-1][1] += n
        else:
            L.append([gap, n])


def pop(L):
    gap = L[-1][0]
    if gap == HOLE:
        raise Unknown
    L[-1][1] -= 1
    if not L[-1][1]:
        L.pop()
    return gap


def encode(gaps):
    L = []
    for g in reversed(gaps):
        push(L, g, 1)
    return L


def decode(L):
    return [g for g, n in reversed(L) for _ in range(n)]


def one_pass(L):
    """One pass over the list, in place; True for the kind F."""
    crossed = []
    while L and L[-1][0] in (0, 3):
        crossed.append(L.pop())
    if not L:
        push(L, 1, 1)
    elif L[-1][0] == HOLE:
        L[-1][1] += 1
    else:
        g = pop(L)
        if g >= 4:
            push(L, g - 4, 1)
            push(L, 1, 1)
        elif g == 1:
            if L:
                s = pop(L)
                if s == 0:
                    raise Halt
                push(L, s - 1, 1)
            push(L, 0, 1)
        elif L:
            push(L, pop(L) + 1, 1)
    kind = False
    for g, n in reversed(crossed):
        if g == 3:
            push(L, 3, n)
            continue
        for _ in range(n):
            kind = not kind
            if kind and L:
                push(L, pop(L) + 2, 1)
    return kind


# ---- many passes -------------------------------------------------------------------------------------------------------------------

def take_threes(L):
    return L.pop()[1] if L and L[-1][0] == 3 else 0


def advance(L, limit=None):
    """Passes up to and including the first one of kind F, at most `limit`: (passes, gaps 3 given to the front, ended with F)."""
    done, given = 0, take_threes(L)
    while limit is None or done < limit:
        if L and L[-1][0] == HOLE:
            if limit is None:
                raise Unknown
            L[-1][1] += limit - done
            return limit, given, False
        if len(L) > 1 and L[-1] == [1, 2] and L[-2][0] == 3 and (limit is None or limit - done >= 3):
            m = L[-2][1]
            del L[-2:]
            d, c, f = advance(L, m if limit is None else min(m, (limit - done) // 3))
            s = d - f
            m += c - s
            done += 3 * s
            if f:
                push(L, 3, m - 1)
                push(L, 5, 1)
                return done + 2, given, True
            push(L, 3, m)
            push(L, 1, 2)
            if s:
                continue
        kind = one_pass(L)
        done += 1
        if kind:
            return done, given, True
        given += take_threes(L)
    return done, given, False


def jump(L):
    """All passes up to the next one of kind F; returns their number."""
    n = take_threes(L)
    d, c, _ = advance(L)
    push(L, 3, n + d - 1 + c)
    push(L, 1, 2)
    return d


# ---- whole cycles ------------------------------------------------------------------------------------------------------------------

class Run:
    """The fast run.  `cycles`: front part -> (passes over the rest, gaps 3 gained, passes in all, leaps)."""

    def __init__(self, L, cycles):
        self.L, self.cycles = L, dict(cycles)
        self.order()
        self.leaps = self.passes = self.largest = 0
        self.anchors = {}

    def order(self):
        self.sorted = sorted(self.cycles.items(), key=lambda kv: -kv[1][3])

    def leap(self):
        self.leaps += 1
        L = self.L
        top = tuple((g, n) for g, n in reversed(L[-FRONT:]))
        for front, (p, gain, total, _) in self.sorted:
            k = len(front)
            if top[:k] != front or len(L) < k + 2 or L[-k - 1][0] != 3 or L[-k - 2][0] == HOLE or L[-k - 1][1] < 2 * gain + 64:
                continue
            d, _, f = advance([list(x) for x in L[:-k - 1]])
            q = (d - f) // p
            if q < 2:
                continue
            rest = [list(x) for x in L[:-k - 1]]
            c = advance(rest, q * p)[1]
            push(rest, 3, L[-k - 1][1] + q * gain + c)
            self.L = rest + L[-k:]
            self.passes += q * total
            self.largest = max(self.largest, q * total)
            return
        d = jump(L)
        self.passes += d
        self.largest = max(self.largest, d)

    def cuts(self):
        """Places where a run of gaps 3 is much longer than all runs in front of it."""
        L, m = self.L, 1
        for j in range(1, min(len(L) - 1, FRONT)):
            g, n = L[-j]
            if g == 3:
                if j > 3 and n > 50 * m:
                    yield j - 1, m.bit_length() // 4, n
                m = max(m, n)

    def look(self):
        """Has a front part come back?  Then measure its cycle with a hole behind it (Brent's search, one anchor per size)."""
        for k, size, n in self.cuts():
            front = tuple((g, c) for g, c in reversed(self.L[-k:]))
            a = self.anchors.get(size)
            if a is None:
                self.anchors[size] = [front, self.leaps, 2, n]
            elif a[0] == front and n > a[3] and front not in self.cycles:
                cycle = self.measure(front, self.leaps - a[1])
                if cycle:
                    self.cycles[front] = cycle
                    self.order()
                    self.anchors = {}
                    return
                a[1] = self.leaps
            elif self.leaps - a[1] >= a[2]:
                self.anchors[size] = [front, self.leaps, 2 * a[2], n]

    def measure(self, front, leaps):
        r = Run([[HOLE, 0], [3, BIG]] + [list(x) for x in reversed(front)], self.cycles)
        try:
            for i in range(2 * leaps + 2):
                r.leap()
                L = r.L
                if len(L) == len(front) + 2 and L[1][0] == 3 and L[1][1] > BIG // 2 and tuple(map(tuple, reversed(L[2:]))) == front:
                    p, gain = L[0][1], L[1][1] - BIG
                    return (p, gain, r.passes, i + 1) if p > 0 and gain > 0 else None
        except Unknown:
            pass
        return None


# ---- commands ----------------------------------------------------------------------------------------------------------------------

def check():
    lists = halts = 0
    for n in range(7):
        for x in itertools.product(range((8, 8, 8, 8, 8, 7, 4)[n]), repeat=n):
            try:
                want = machine_pass(x)
            except Halt:
                want = None
            L = encode(x)
            try:
                got = one_pass(L)
                got = ([1, 1] if got else [3]) + decode(L)
            except Halt:
                got = None
                halts += 1
            assert got == want, (x, got, want)
            lists += 1
    print(f"{lists} lists agree with the machine, {halts} of them halt")


def direct(start):
    seen = {}
    for n, gaps in visits({}, start, 4 * 10 ** 6):
        seen[tuple(gaps)] = n
    L, jumps, last = encode(START[start]), 0, 0
    while tuple(decode(L)) in seen:
        assert seen[tuple(decode(L))] > last
        last = seen[tuple(decode(L))]
        jump(L)
        jumps += 1
    print(f"start {start}: {jumps} jumps land on visits of the direct run, up to step {last}")


def run(start, seconds):
    r, t, show = Run(encode(START[start]), {}), time.time(), 1000
    while time.time() - t < seconds:
        r.leap()
        r.look()
        if r.leaps >= show:
            show *= 2
            print(f"{r.leaps} leaps, {time.time() - t:.0f} s: about 10^{0.602 * r.largest.bit_length():.0f} steps, "
                  f"{len(r.L)} entries, {len(r.cycles)} cycles", flush=True)
    print(f"{r.leaps} leaps: about 10^{0.602 * r.largest.bit_length():.0f} steps, no halt")
    for front, (p, gain, _, leaps) in sorted(r.cycles.items(), key=lambda kv: kv[1][3]):
        print(f"  {leaps} leaps, {p} passes over the rest, {gain} gaps gained, front " + " ".join(f"{g}^{n}" for g, n in front))


if __name__ == "__main__":
    if sys.argv[1:] == ["check"]:
        check()
    elif sys.argv[1:2] == ["direct"]:
        direct(sys.argv[2])
    elif sys.argv[1:2] == ["run"]:
        run(sys.argv[2], float(sys.argv[3]))
    else:
        print(__doc__)
