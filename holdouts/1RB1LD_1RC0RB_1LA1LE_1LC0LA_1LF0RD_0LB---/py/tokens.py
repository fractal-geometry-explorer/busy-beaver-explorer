#!/usr/bin/env python3
"""Token simulator of 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---, with exact step counts.

A frame is the tape when A reads a 0 after a left move:

  L   the gaps left of the head, far to near: the gap g is a 1 and then g cells 0
  n   the ones right of the head
  D   the digits after them, near end last, as [digit, count]: the digit d is the block 1^(2d+1)
  e   the last block

Two rules cover every frame but the bad ones (`stepS`, `stepT`); the others are run cell by cell (`raw`).  `big` skips
many rules at once: the digits make 2^d trips to merge, and the gaps only depend on the number of trips.  The laws
are proved in ../lean/Tokens.lean and ../lean/Jumps.lean.

usage: tokens.py test                 rules against the raw machine, jumps against the rules (about 30 s)
       tokens.py run SECONDS          run from blank tape and print every time the digits are used up
       tokens.py chain2x STATE        compare with the state.txt of a tools/py/chain2/chain2x.cpp checkpoint (mirror image)
"""
import copy
import random
import sys
import time

MACHINE = "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---"
TABLE = {}
for state, text in enumerate(MACHINE.split("_")):
    for bit in (0, 1):
        p = text[3 * bit:3 * bit + 3]
        TABLE[state, bit] = None if p[0] == "-" else (int(p[0]), 1 if p[1] == "R" else -1, ord(p[2]) - 65)


class Halt(Exception):
    """The machine halts after args[0] steps from the frame."""


class Frame:
    def __init__(self, L, n, D, e):
        self.L, self.n, self.D, self.e = L, n, D, e

    def key(self):
        return tuple(self.L), self.n, tuple(map(tuple, self.D)), self.e


def start():
    """The first frame of the run from blank tape, at step 5."""
    return Frame([], 0, [], 2), 5


# ---- the digits -----------------------------------------------------------------------------------------------------

def push(D, d, count=1):
    if count == 0:
        return
    if D and D[-1][0] == d:
        D[-1][1] += count
    else:
        D.append([d, count])


def pop(D):
    d = D[-1][0]
    D[-1][1] -= 1
    if D[-1][1] == 0:
        D.pop()
    return d


def trip(f):
    """d e r -> 0^d (e+1) r"""
    d = pop(f.D)
    if f.D:
        push(f.D, pop(f.D) + 1)
    else:
        f.e += 2
    push(f.D, 0, d)


def trips(f, t):
    """t trips; returns the sum of the lengths of the front blocks over them"""
    w = 0
    while t:
        d = pop(f.D)
        q = t >> d
        if q == 0:
            push(f.D, d)
            trip(f)
            t -= 1
            w += 2 * d + 1
        elif not f.D:
            assert t == 1 << d
            f.e += 2 * (d + 1)
            return w + (3 << d) - 2
        elif f.D[-1][0] == 0:
            k = min(f.D[-1][1], (q + 1).bit_length() - 1)       # d swallows k digits 0
            f.D[-1][1] -= k
            if f.D[-1][1] == 0:
                f.D.pop()
            t -= ((1 << k) - 1) << d
            w += ((3 << k) - 3 << d) - 2 * k
            push(f.D, d + k)
        else:
            t -= 1 << d
            w += (3 << d) - 2
            push(f.D, pop(f.D) + d + 1)
    return w


def trips_left(f):
    """trips until the front digit has merged into the last block"""
    d = None
    t = 0
    for digit, count in reversed(f.D):
        if d is None:
            d = digit
            count -= 1
        if digit == 0:
            t += ((1 << count) - 1) << d
            d += count
        else:
            for _ in range(count):
                t += 1 << d
                d += digit + 1
    return 0 if d is None else t + (1 << d)


# ---- the gaps -------------------------------------------------------------------------------------------------------

def cycles_left(f):
    """pairs of rules S T up to the first T that meets a gap 0 or 1, None if there is none"""
    N = f.n // 3
    t = 0
    free = 0
    for g in reversed(f.L):
        k = g // 3 + 1 - free
        t += ((1 << k) - 1) << (N - 1)
        N += k
        if g % 3 != 2:
            return t
        N += 1
        free = 1
    return None


def cycles(f, t):
    """t pairs of rules S T on the gaps; returns the sum of n over the S rules plus 3 for every gap 2 used up"""
    N = f.n // 3
    L = f.L
    free = False
    w = 0
    while t or free:
        if free:
            if not L:
                free = False
                continue
            g = L.pop()
            if g == 2:
                N += 1
                w += 3
            else:
                assert g > 2
                L.append(g - 3)
                free = False
            continue
        q = t >> (N - 1)
        if q == 0:
            w += 3 * N
            L.append(3 * N - 4)
            N = 1
            t -= 1
            continue
        j = (q + 1).bit_length() - 1
        k = min(L[-1] // 3 + 1, j) if L else j
        t -= ((1 << k) - 1) << (N - 1)
        w += (9 * ((1 << k) - 1) << (N - 1)) - 3 * k
        N += k
        if L and k == L[-1] // 3 + 1:
            assert L.pop() % 3 == 2
            N += 1
            w += 3
            free = True
        elif L:
            L[-1] -= 3 * k
    f.n = 3 * N
    return w


# ---- rules and jumps ------------------------------------------------------------------------------------------------

def bad(f):
    """T would meet a gap 0 or 1"""
    i = len(f.L) - 1
    while i >= 0 and f.L[i] == 2:
        i -= 1
    return i >= 0 and f.L[i] < 2


def stepS(f):
    c = f.n + 6 * (2 * f.D[-1][0] + 1) + 4
    f.L.append(f.n - 1)
    f.n = 0
    trip(f)
    return c


def stepT(f):
    c = 0
    while f.L and f.L[-1] == 2:
        f.L.pop()
        c += 1
    if f.L:
        f.L[-1] -= 3
    f.n = 3 * (c + 1)
    w = 6 * (2 * f.D[-1][0] + 1) + 7 + 3 * c
    trip(f)
    return w


def tape(f):
    """cells left of the head (far to near), cells from the head on"""
    left = []
    for g in f.L:
        left += [1] + [0] * g
    right = [0] + [1] * f.n + [0]
    for d, count in reversed(f.D):
        right += ([1] * (2 * d + 1) + [0]) * count
    return left, right + [1] * f.e


def parse(left, right):
    """the frame of a tape without blank cells at its ends, or None"""
    if not right or right[0]:
        return None
    blocks = [len(b) for b in "".join(map(str, right[1:])).split("0")]
    n, blocks = blocks[0], blocks[1:]
    if not blocks or 0 in blocks or any(b % 2 == 0 for b in blocks[:-1]):
        return None
    D = []
    for b in reversed(blocks[:-1]):
        push(D, (b - 1) // 2)
    L = [len(g) for g in "".join(map(str, left)).split("1")[1:]]
    return Frame(L, n, D, blocks[-1])


def raw(f, any_gap=False):
    """the next frame, run cell by cell, and the steps; without any_gap only frames whose first gap is not 0 count"""
    l, r = tape(f)
    r.reverse()
    state = k = move = 0
    while True:
        bit = r.pop() if r else 0
        if k and state == 0 and bit == 0 and move == -1:
            i = 0
            while i < len(l) and l[i] == 0:
                i += 1
            right = (r + [0])[::-1]
            while right and right[-1] == 0:
                right.pop()
            g = parse(l[i:], right)
            if g and (any_gap or not (g.L and g.L[-1] == 0)):
                return g, k
        act = TABLE[state, bit]
        if act is None:
            raise Halt(k)
        write, move, state = act
        k += 1
        if move == 1:
            l.append(write)
        else:
            r.append(write)
            r.append(l.pop() if l else 0)


def step(f):
    """one rule in place; returns its name and the machine steps"""
    if f.D and f.n > 0:
        return "S", stepS(f)
    if f.D and not bad(f):
        return "T", stepT(f)
    g, k = raw(f)
    f.L, f.n, f.D, f.e = g.L, g.n, g.D, g.e
    return "raw", k


def jump(f, t):
    """t pairs of rules S T at once; returns the machine steps"""
    return cycles(f, t) + 6 * trips(f, 2 * t) + 11 * t


def room(f):
    """how many pairs S T can be jumped over"""
    if f.n == 0 or f.n % 3 or not f.D:
        return 0
    a = (trips_left(f) - 1) // 2
    b = cycles_left(f)
    return max(a if b is None else min(a, b - 1), 0)


# ---- commands -------------------------------------------------------------------------------------------------------

def test():
    f, steps = start()
    for _ in range(40000):
        h = copy.deepcopy(f)
        kind, c = step(f)
        if kind != "raw":
            s = 0
            while s < c:
                h, k = raw(h, True)
                s += k
            assert s == c and h.key() == f.key()
        steps += c
    print("rules = raw machine: 40000 rules,", steps, "steps")
    f, steps = start()
    jumps = 0
    for _ in range(4000):
        t = room(f)
        if 0 < t <= 20000:
            g = copy.deepcopy(f)
            w = jump(f, t)
            assert w == sum(step(g)[1] for _ in range(2 * t)) and f.key() == g.key()
            jumps += 1
            steps += w
        steps += step(f)[1]
    print("jumps = rules:", jumps, "jumps,", steps, "steps")
    random.seed(1)
    count = 0
    while count < 1500:
        D = []
        for _ in range(random.randrange(1, 8)):
            push(D, random.choice([0, 0, 1, 2, 3]))
        f = Frame([random.choice([2, 2, 2, 5, 8, 3, 4, 11, 1]) for _ in range(random.randrange(7))],
                  3 * random.randrange(1, 7), D, 2)
        if room(f) < 1:
            continue
        g = copy.deepcopy(f)
        t = random.randrange(1, min(room(f), 1000) + 1)
        assert jump(f, t) == sum(step(g)[1] for _ in range(2 * t)) and f.key() == g.key()
        count += 1
    print("jumps = rules on random frames:", count)


def run(seconds):
    f, steps = start()
    t0 = time.time()
    ends = 0
    try:
        while time.time() - t0 < seconds:
            t = room(f)
            if t:
                steps += jump(f, t)
            if not f.D:
                ends += 1
                print("digits used up", ends, "at 2^%d steps, n = %d, last block %d, %d gaps, far gap %s" %
                      (steps.bit_length() - 1, f.n, f.e, len(f.L), f.L[0] if f.L else None), flush=True)
            steps += step(f)[1]
    except Halt as h:
        print("HALT at 2^%d steps" % ((steps + h.args[0]).bit_length() - 1))
        return
    print("no halt in 2^%d steps" % (steps.bit_length() - 1))


def chain2x(path):
    want = {}
    for line in open(path):
        p = line.split(None, 1)
        if p[0] in ("t", "h", "q", "tape"):
            want[p[0]] = p[1].strip()
    target, head = int(want["t"]), int(want["h"])
    f, steps = start()
    while True:
        lo, hi = 0, room(f)
        g = copy.deepcopy(f)
        if hi and steps + jump(g, hi) <= target:
            lo = hi
        while lo < hi:                                        # the longest jump that does not pass the target
            m = (lo + hi + 1) // 2
            if steps + jump(copy.deepcopy(f), m) <= target:
                lo = m
            else:
                hi = m - 1
        if lo:
            steps += jump(f, lo)
        g = copy.deepcopy(f)
        c = step(g)[1]
        if steps + c > target:
            break
        f, steps = g, steps + c
    l, r = tape(f)
    r.reverse()
    state = 0
    for _ in range(target - steps):
        write, move, state = TABLE[state, r.pop() if r else 0]
        if move == 1:
            l.append(write)
        else:
            r.append(write)
            r.append(l.pop() if l else 0)
    ones = {i + 1 for i, c in enumerate(reversed(l)) if c} | {-i for i, c in enumerate(reversed(r)) if c}
    same = ones == {int(x) - head for x in want["tape"].split()[1:]} and state == int(want["q"])
    print("step", target, "ones", len(ones), "SAME TAPE, HEAD AND STATE" if same else "DIFFERENT")
    sys.exit(not same)


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    {"test": test, "run": lambda: run(float(sys.argv[2])), "chain2x": lambda: chain2x(sys.argv[2])}[sys.argv[1]]()
