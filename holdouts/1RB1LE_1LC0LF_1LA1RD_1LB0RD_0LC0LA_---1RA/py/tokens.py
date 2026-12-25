#!/usr/bin/env python3
"""Token model of 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA: the rules, the jumps, and their tests.

A frame is (L, p, R), the tape when A reads a 0.  The lists are kept with the end near the head last:

  L   the gaps left of the head: the gap g is a 1 and then g cells 0
  p   the ones right of the head
  R   the blocks after them: the block b is a 0 and then b cells 1; the block 4d+1 is the digit d

`step` is the complete rule set.  `trips` applies many trips of the head to the word R at once, and `up`, `down` and
`walk` are the jumps built on it.  All of it is proved in ../lean/Tokens.lean and ../lean/Jumps.lean; ../c/tokens.cpp
is the same simulator in C++.

usage: tokens.py test             rules against the raw machine, trips and jumps against the rules (a few seconds)
       tokens.py run SECONDS      run from blank tape and print every time the word R is used up
"""
import random
import sys
import time

MACHINE = "1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA"
TABLE = {}
for state, text in enumerate(MACHINE.split("_")):
    for bit in (0, 1):
        q = text[3 * bit:3 * bit + 3]
        TABLE[state, bit] = None if q[0] == "-" else (int(q[0]), 1 if q[1] == "R" else -1, ord(q[2]) - 65)


class Halt(Exception):
    pass


def step(L, p, R):
    """one rule in place; returns the new p"""
    b = R.pop() if R else 1
    x = R.pop() if R else 0
    if b >= 2:                                      # the block becomes a gap
        L.extend([0] * p)
        L.append(b - 2)
        return 3 + x
    w = p + 1 if p else 1                           # E goes back over w ones and into the gaps
    k = 3 + x
    while True:
        while L and L[-1] == 0:
            L.pop()
            w += 1
        k += 1
        for _ in range((w - 1) // 2):
            R.append(k)
            k = 1
        if w % 2 == 0:
            R.append(k)
            if L:
                L[-1] -= 1
            return 0
        if L and L[-1] == 1:
            if len(L) == 1 or L[-2]:
                raise Halt
            L.pop()
            return k + 1
        R.append(k)
        k = 1
        if not L or L[-1] >= 3:
            if L:
                L[-1] -= 3
            return 1
        L.pop()                                     # a gap 2 is used up
        w = 1


def digit(b):
    return b >> 2 if b % 4 == 1 else None


def horizon(R, i):
    """trips that R[0..i] can make before its far end matters"""
    if i < 2 or digit(R[i]) is None:
        return 0
    d = digit(R[i])
    t = 0
    while i >= 2:
        c = digit(R[i - 1])
        if c is None:
            break
        if c:
            return t + ((horizon(R, i - 2) >> (c - 1)) << d)
        t += 1 << d
        e = digit(R[i - 2])
        if e is None:
            break
        d += e + 1
        i -= 2
    return t


def trips(R, t):
    """t trips, t <= horizon: d 0 e r -> 0^(2d) (e+1) r and d c s -> 0^(2d+1) c s', s' = s after 2^(c-1) trips"""
    while t:
        d = R.pop() >> 2
        c = R.pop() >> 2
        q = t >> d
        if c == 0 and q:                            # 2^d trips merge d 0 e into d+e+1
            t -= 1 << d
            R.append(R.pop() + 4 * (d + 1))
        elif c == 0:
            t -= 1
            R.append(R.pop() + 4)
            R.extend([1] * (2 * d))
        else:                                       # 2^d trips over d c s are 2^(c-1) trips over s
            t -= q << d
            trips(R, (q + (t > 0)) << (c - 1))
            R.append(4 * c + 1)
            if t == 0:
                R.append(4 * d + 1)
                return
            t -= 1
            R.extend([1] * (2 * d + 1))


def up(L, p, R):
    """gap -4m, first digit a -> a+m, for the largest m; returns the trips made"""
    if p or not R or not L or digit(R[-1]) in (None, 0) or L[-1] < 4:
        return 0
    a = R[-1] >> 2
    m = min(L[-1] >> 2, ((horizon(R, len(R) - 2) >> (a - 1)) + 1).bit_length() - 1)
    if m == 0:
        return 0
    R.pop()
    t = ((1 << m) - 1) << (a - 1)
    trips(R, t)
    R.append(4 * (a + m) + 1)
    L[-1] -= 4 * m
    return t


def down(L, p, R):
    """first digit a -> a-m and m new gaps 3, for the largest m; returns the trips made"""
    if p or len(R) < 4 or (digit(R[-1]) or 0) < 2:
        return 0
    a = R[-1] >> 2
    top = 1 << (a - 1)
    h = horizon(R, len(R) - 2)
    m = a - 1 if top - 1 <= h else a - 1 - (top - h - 1).bit_length()
    if m <= 0:
        return 0
    R.pop()
    t = top - (1 << (a - 1 - m))
    trips(R, t)
    L.extend([3] * m)
    R.append(4 * (a - m) + 1)
    return t


def walk(L, p, R):
    """a run of gaps 3 behind a gap 0: each one adds 4 to the second block"""
    if p != 1 or len(R) < 2 or R[-1] != 1 or not L or L[-1]:
        return 0
    m = 0
    while len(L) > m + 1 and L[-2 - m] == 3:
        m += 1
    if m:
        del L[-1 - m:]
        L.append(0)
        R[-2] += 4 * m
    return m


# ---- commands -------------------------------------------------------------------------------------------------------

def tape(L, p, R):
    left = []
    for g in L:
        left += [1] + [0] * g
    right = [0] + [1] * p
    for b in reversed(R):
        right += [0] + [1] * b
    return left, right


def raw_reaches(f, g, limit):
    """the raw machine goes from frame f to frame g; g None: it halts"""
    def strip(l, r):
        return "".join(map(str, l)).lstrip("0"), "".join(map(str, r)).rstrip("0")
    want = g and strip(*tape(*g))
    l, r = tape(*f)
    r.reverse()
    state = 0
    for k in range(limit):
        bit = r.pop() if r else 0
        if want and k and state == 0 and bit == 0 and strip(l, [0] + r[::-1]) == want:
            return True
        act = TABLE[state, bit]
        if act is None:
            return g is None
        write, move, state = act
        if move == 1:
            l.append(write)
        else:
            r.append(write)
            r.append(l.pop() if l else 0)
    return False


def test():
    random.seed(1)
    halts = 0
    for _ in range(6000):
        L = [random.choice([0, 0, 0, 1, 2, 3, 3, 4, 7]) for _ in range(random.randrange(9))]
        p = random.choice([0, 0, 1, 2, 3, 4, 7])
        R = [random.choice([1, 1, 1, 2, 4, 5, 6, 9]) for _ in range(random.randrange(6))]
        l, r = list(L), list(R)
        try:
            g = (l, step(l, p, r), r)
            g = (l, g[1], r)
        except Halt:
            g = None
            halts += 1
        assert raw_reaches((L, p, R), g, 5000), (L, p, R)
    print("rules = raw machine: 6000 random frames,", halts, "of them halt")
    counts = {}
    for _ in range(3000):
        a = random.randint(1, 6)
        R = [4 * random.choice([0, 0, 0, 1, 1, 2, 3]) + 1 for _ in range(random.randint(8, 40))] + [4 * a + 1]
        L = [random.choice([3, 7, 0]) for _ in range(4)] + [random.choice([0, 3, 7, 12])]
        for name, jump in (("up", up), ("down", down)):
            l, r = list(L), list(R)
            if not jump(l, 0, r):
                continue
            x, q, y = list(L), 0, list(R)
            for _ in range(100000):
                q = step(x, q, y)
                if (x, q, y) == (l, 0, r):
                    break
            else:
                raise AssertionError((name, L, R))
            counts[name] = counts.get(name, 0) + 1
    print("jumps = rules:", counts)


def run(seconds):
    L, p, R = [], 0, []
    t0 = time.time()
    n = moves = 0                                   # n counts machine steps from below
    try:
        while time.time() - t0 < seconds:
            n += 4 * up(L, p, R) + 4 * down(L, p, R) + walk(L, p, R)
            if not R and moves > 50:
                print("word used up at move %d, more than 2^%d steps, %d gaps, p = %d" %
                      (moves, n.bit_length() - 1, len(L), p), flush=True)
            p = step(L, p, R)
            n += 1
            moves += 1
    except Halt:
        print("HALT after more than 2^%d steps" % (n.bit_length() - 1))
        return
    print("no halt in 2^%d steps" % (n.bit_length() - 1))


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    {"test": test, "run": lambda: run(float(sys.argv[2]))}[sys.argv[1]]()
