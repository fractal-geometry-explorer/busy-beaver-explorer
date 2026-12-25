#!/usr/bin/env python3
"""The resets of 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA, the times when the word right of the head is used up.

At a reset only the gaps (far to near) and p ones are left.  The list is clean if its nonzero gaps are 3 mod 4 with
multiples of 4 gaps 0 between them; one more gap 0 at the far end is allowed, and `bit` says whether it is there.
The reset is A(m) if p = 4m + 3, and B(m) if p = 9 with 4m gaps 0 next to the head.  When p = 3 the reset with p = 9
follows two rules later and is counted instead.  Law, measured for m >= 2 (not proved), from one reset to the next:

  bit 0:   A(m) -> B(m)       B(m) -> A(m + 2)
  bit 1:   A(m) -> A(m - 1)   B(m) -> B(m)

and the next list is clean again.  From A(1) the next list is not clean.

usage: resets.py run SECONDS          the resets from blank tape against the law
       resets.py clean SECONDS        random clean lists: no halt up to the next reset
       resets.py law SECONDS          random clean lists with the right end of the real run: the law, and visits to A(1)
       resets.py ends SECONDS         random clean lists that end in 0^(4z) 3: the law for m = 2 to 6, and halts within two
                                      resets of A(1), for z = 0 to 9
"""
import random
import sys
import time

from tokens import Halt, down, step, up, walk

# the gaps next to the head at the resets of the real run (each number: a gap 3, then so many gaps 0; then a gap 3)
RIGHT_END = [y for z in (36, 32, 12, 8, 36) for y in [3] + [0] * z] + [3]


def clean(L):
    zeros = 0
    for g in reversed(L):
        if g == 0:
            zeros += 1
        elif zeros % 4 or g % 4 != 3:
            return False
        else:
            zeros = 0
    return zeros % 4 == 0 or (zeros == 1 and L[0] == 0)


def bit(L):
    return int(bool(L) and L[0] == 0)


def name(L, p):
    if p != 9:
        return "A", (p - 3) // 4
    zeros = 0
    while zeros < len(L) and L[-1 - zeros] == 0:
        zeros += 1
    return "B", zeros // 4


def law(reset, b):
    kind, m = reset
    if kind == "A":
        return ("A", m - 1) if b else ("B", m)
    return ("B", m) if b else ("A", m + 2)


def next_reset(L, p, R, deadline, limit=None):
    """run to the next reset, in place; returns p, or None when the time or the limit on the rules is up"""
    first, count = True, 0
    while first or R or p == 3:
        if not first or R:
            up(L, p, R)
            down(L, p, R)
            walk(L, p, R)
        if not first and not R and p != 3:
            break
        p, first, count = step(L, p, R), False, count + 1
        if count % 1000 == 0 and time.time() > deadline or count == limit:
            return None
    return p


def run(seconds):
    deadline = time.time() + seconds
    L, p, R, expected = [], 0, [], None
    while True:
        p = next_reset(L, p, R, deadline)
        if p is None:
            return
        now = name(L, p)
        print("%s(%d) bit %d  %5d gaps, %s  %s" % (*now, bit(L), len(L), "clean" if clean(L) else "not clean",
              "" if expected is None else "as the law says" if expected == now else "NOT the law"))
        expected = law(now, bit(L)) if clean(L) and now[1] >= 2 else None


def random_clean(k):
    L = [0] if random.random() < 0.5 else []
    for _ in range(k):
        L += [random.choice([3, 3, 3, 7, 11])] + [0] * (4 * random.choice([0, 0, 1, 1, 2, 3]))
    return L


def test_clean(seconds):
    random.seed(1)
    deadline, count, cut = time.time() + seconds, 0, 0
    while time.time() < deadline:
        L, p = random_clean(random.randint(1, 6)) + [3], random.choice([9, 11, 15, 19, 23, 27])
        if p == 9:
            L += [0] * (4 * random.randint(1, 9))
        try:
            if next_reset(L, p, [], deadline, 8000) is None:
                cut += 1
        except Halt:
            sys.exit("a clean list halts before the next reset")
        count += 1
    print("%d random clean lists: none halts up to the next reset (%d stopped after 8000 rules)" % (count, cut))


def test_law(seconds):
    random.seed(2)
    deadline = time.time() + seconds
    good = bad = visits = halts = ones = 0
    while time.time() < deadline:
        L, R, p = random_clean(random.randint(1, 3)) + RIGHT_END, [], random.choice([7, 9, 11, 15, 19, 23, 27])
        if p == 9:
            L += [0] * (4 * random.randint(2, 6))
        try:
            for _ in range(3 if p == 7 else 1):
                now, b, was_clean = name(L, p), bit(L), clean(L)
                visits += now == ("A", 1)
                p = next_reset(L, p, R, deadline, 20000)
                if p is None:
                    break
                if was_clean and now[1] >= 2:
                    ones += bit(L)
                    if name(L, p) == law(now, b) and clean(L):
                        good += 1
                    else:
                        bad += 1
        except Halt:
            halts += 1
    print("law right %d times, wrong %d times; bit 1 after %d of them; %d visits to A(1), %d halts"
          % (good, bad, ones, visits, halts))


def test_ends(seconds):
    random.seed(3)
    deadline = time.time() + seconds
    zs = range(10)
    right, tried, halts, visits, cut = ([0] * 10 for _ in range(5))
    while time.time() < deadline:
        z = random.choice(zs)
        L, R = random_clean(random.randint(2, 5)) + [3] + [0] * (4 * z) + [3], []
        if random.random() < 0.5:
            now = random.choice("AB"), random.randint(2, 6)
            p = 4 * now[1] + 3
            if now[0] == "B":
                p = 9
                L += [0] * (4 * now[1])
            b = bit(L)
            p = next_reset(L, p, R, deadline, 5000)
            if p is not None:
                tried[z] += 1
                right[z] += clean(L) and name(L, p) == law(now, b)
        else:
            p = 7
            visits[z] += 1
            try:
                for _ in range(2):
                    p = next_reset(L, p, R, deadline, 5000)
                    if p is None:
                        cut[z] += 1
                        break
            except Halt:
                halts[z] += 1
    print(" z    law right / tried     halts / visits to A(1) (stopped after 5000 rules, or in an endless loop)")
    for z in zs:
        print("%2d  %8d / %-8d   %8d / %d (%d)" % (z, right[z], tried[z], halts[z], visits[z], cut[z]))


if __name__ == "__main__":
    modes = {"ends": test_ends, "run": run, "clean": test_clean, "law": test_law}
    if len(sys.argv) != 3 or sys.argv[1] not in modes:
        sys.exit(__doc__)
    modes[sys.argv[1]](float(sys.argv[2]))
