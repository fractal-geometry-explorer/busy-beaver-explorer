#!/usr/bin/env python3
"""The resets of 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA, the times when the word right of the head is used up.

At a reset only the gaps (far to near) and p ones are left.  The list is clean if its nonzero gaps are 3 mod 4 with
multiples of 4 gaps 0 between them, before the first and after the last; one more gap 0 at the far end is allowed, and `bit`
says whether it is there.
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
       resets.py tails SECONDS        five long right ends, each with every list of up to 4 further gaps (runs of 0, 4 or 8
                                      gaps 0; gaps 3 and 7): the law, and whether the run has a digit moment
       resets.py moments SECONDS      random clean lists with right ends of any length: digit moments against the next list
       resets.py words SECONDS        random clean lists left of random digit words, not only gaps 0: the next list, by the
                                      number of digits
       resets.py split SECONDS [SEED] how the next list depends on m, on the kind and on the bit (see test_split)
       resets.py heavy SECONDS [RUNS] lists with the last RUNS (4 to 8) runs of the real right end, then one more run of gaps 0 and
                                      a gap, of any weight: when is the next list irregular?
       resets.py chain Z1,Z2,... M    the smaller resets on the way: the word on the right holds only digits and p is odd
       resets.py frozen SECONDS       the run from A(6) at the real right end: how much of the right end stays from reset to
                                      reset

A digit moment is a time with only gaps 0 on the left, n of them with n % 4 < 2, and on the right only digits (blocks
4d + 1), at least one, before a last block that is a positive multiple of 4.  Lean (Digits.lean): the next list is clean.
"""
import itertools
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
    return zeros % 4 < 2


def bit(L):
    zeros = 0
    while zeros < len(L) and L[zeros] == 0:
        zeros += 1
    return zeros % 4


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


def digit_moment(L, p, R):
    return (not any(L) and (len(L) + p) % 4 < 2 and len(R) > 1 and R[0] % 4 == 0 and R[0] > 0
            and all(b % 4 == 1 for b in R[1:]))


def next_reset(L, p, R, deadline, limit=None, moments=None):
    """run to the next reset, in place; returns p, or None when the time or the limit on the rules is up; the digit moments
    on the way are appended to moments"""
    first, count = True, 0
    while first or R or p == 3:
        if not first or R:
            up(L, p, R)
            down(L, p, R)
            walk(L, p, R)
        if moments is not None and digit_moment(L, p, R):
            moments.append((len(L) + p, R[::-1]))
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
                    ones += bit(L) == 1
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


def start(kind, m, L):
    """the list and p of a reset A(m) or B(m) with the list L before its last gaps 0"""
    return (L + [0] * (4 * m), 9) if kind == "B" else (L, 4 * m + 3)


def test_tails(seconds):
    random.seed(4)
    deadline = time.time() + seconds
    ends = [(9,), (9, 2), (9, 2, 3), (9, 2, 3, 8), (9, 2, 3, 9)]
    pairs = list(itertools.product((0, 1, 2), (3, 7)))
    jobs = [(end, tail) for n in range(5) for tail in itertools.product(pairs, repeat=n) for end in ends]
    random.shuffle(jobs)
    count = {end: [0] * 5 for end in ends}
    for end, tail in jobs:
        if time.time() > deadline:
            print("time is up")
            break
        for kind, b in itertools.product("AB", (0, 1)):
            L = [0] * b
            for z, g in tail:
                L += [g] + [0] * (4 * z)
            L.append(3)
            for z in reversed(end):
                L += [0] * (4 * z) + [3]
            m, moments = random.randint(2, 4), []
            L, p = start(kind, m, L)
            p = next_reset(L, p, [], deadline + 5, 20000, moments)
            row = count[end]
            row[0] += 1
            if p is None:
                row[1] += 1
                continue
            good = clean(L) and name(L, p) == law((kind, m), b)
            row[2] += good
            row[3] += good and bool(moments)
            row[4] += not good and bool(moments)
    print("runs of 4 gaps 0 from the right      tried  stopped  law right  with a moment  law wrong, with a moment")
    for end in ends:
        print("%-34s %7d %8d %10d %14d %25d" % (end, *count[end]))


def test_moments(seconds):
    random.seed(5)
    deadline = time.time() + seconds
    table = {}
    while time.time() < deadline:
        L, moments = random_clean(random.randint(1, 6)) + [3], []
        L, p = start(random.choice("AB"), random.randint(1, 6), L)
        p = next_reset(L, p, [], deadline, 8000, moments)
        if p is not None:
            key = bool(moments), clean(L)
            table[key] = table.get(key, 0) + 1
    for (moment, regular), n in sorted(table.items()):
        print("%-16s next list %-10s %8d" % ("digit moment," if moment else "no digit moment,",
                                             "clean" if regular else "not clean", n))


def test_split(seconds, seed=7):
    """Take a list with a long right end and vary only the bit b, the kind and m.  Expected: the next bit is b or 1 - b for
    all of them, and the next list is a word W_b, which does not depend on the kind or on m, after
    nothing for e = 2 and 3^(e - 3) 7 for e >= 3 (far to near), where e = b + the next m."""
    random.seed(seed)
    deadline = time.time() + seconds
    lists = right = wrong = flips = 0
    while time.time() < deadline:
        body = random_clean(random.randint(0, 5))
        if body[:1] == [0]:
            body = body[1:]
        body += [3] + [0] * 8 + [3] + [0] * 36 + [3]
        change, word = None, {}
        lists += 1
        for b, m, kind in itertools.product((0, 1), (2, 1, 3, 4, 6), "AB"):
            if (kind, m) == ("A", 1):
                continue
            L, p = start(kind, m, [0] * b + body)
            p = next_reset(L, p, [], deadline + 60)
            new = name(L, p)
            L = L[:len(L) - 4 * new[1]] if new[0] == "B" else L
            e = b + new[1]
            far = [3] * (e - 3) + [7] if e > 2 else []
            if change is None:
                change = b ^ bit(L)
                flips += change
            now, L = bit(L), L[bit(L):]
            word.setdefault(b, L)                       # from A(2), the first one
            if new == law((kind, m), b) and now == b ^ change and L == far + word[b]:
                right += 1
            else:
                wrong += 1
    print("%d lists, %d of them change the bit; next resets as expected: %d, others: %d" % (lists, flips, right, wrong))


def test_heavy(seconds, runs=4):
    """the last run has 4z gaps 0, the gap behind it is 4y - 1; the runs on its right have 4 z_i gaps 0"""
    random.seed(8)
    deadline = time.time() + seconds
    right_end = [9, 2, 3, 8, 9, 3, 5, 6][:runs]
    total = sum(right_end)
    table = {}
    halts = 0
    while time.time() < deadline:
        z = max(1, total + random.randint(-12, 12))
        y = max(1, z + random.randint(-5, 5))
        L = [random.choice((3, 3, 7)) for _ in range(random.randint(0, 4))] + [4 * y - 1] + [0] * (4 * z) + [3]
        for w in reversed(right_end):
            L += [0] * (4 * w) + [3]
        try:
            p = next_reset(L, 4 * random.randint(2, 6) + 3, [], deadline + 20, 20000)
        except Halt:
            halts += 1
            continue
        if p is not None:
            key = z - total + runs
            row = table.setdefault(key, [0, 0])
            row[0] += 1
            row[1] += not clean(L)
    print("z - (sum of z_i - 1)    irregular / tried        (%d halts)" % halts)
    for key in sorted(table):
        print("%19d    %9d / %d" % (key, table[key][1], table[key][0]))


def capacity(R):
    """log2, about, of the trips a digit word allows: the digits with alternating signs, and 1/2 for each"""
    return sum((-1) ** i * (b // 4) + 0.5 for i, b in enumerate(reversed(R)))


def chain(runs, m):
    L, R = [3], []
    for z in reversed(runs):
        L += [0] * (4 * z) + [3]
    p, first = 4 * m + 3, True
    while True:
        if not first:
            up(L, p, R)
            down(L, p, R)
            walk(L, p, R)
        if p % 2 and p > 3 and clean(L) and all(b % 4 == 1 for b in R[1:]):
            gaps = " ".join("%d^%d" % (g, len(list(same))) for g, same in itertools.groupby(reversed(L)))
            word = " ".join("%d^%d" % (b // 4, len(list(same))) for b, same in itertools.groupby(reversed(R[1:])))
            print("p = %d  gaps %s  digits %s  capacity %.1f" % (p, gaps, word, capacity(R)))
            if not R and not first:
                return
        p, first = step(L, p, R), False


def test_words(seconds):
    random.seed(6)
    deadline = time.time() + seconds
    lengths = range(1, 12)
    tried, bad, cut = ([0] * 12 for _ in range(3))
    while time.time() < deadline:
        k, L = random.choice(lengths), random_clean(random.randint(1, 9))
        R = [4 * random.randint(1, 3)] + [4 * random.choice([0, 0, 1, 1, 2]) + 1 for _ in range(k)]
        tried[k] += 1
        if next_reset(L, 0, R, deadline, 5000) is None:
            cut[k] += 1
        else:
            bad[k] += not clean(L)
    print("digits    next list not clean / tried (stopped after 5000 rules, or in an endless loop)")
    for k in lengths:
        print("%6d    %8d / %d (%d)" % (k, bad[k], tried[k], cut[k]))


def frozen(seconds):
    deadline = time.time() + seconds
    L, p, before = [0] + RIGHT_END, 27, None
    while p is not None:
        # leave out the gaps 0 of B(m), and with them the difference between A and B
        now = L[:max(i for i, g in enumerate(L) if g) + 1]
        same = 0
        if before is not None:
            while same < min(len(now), len(before)) and now[-1 - same] == before[-1 - same]:
                same += 1
        print("%s(%d) bit %d  %6d gaps, the last %d as at the reset before" % (*name(L, p), bit(L), len(L), same))
        before, moments = now, []
        p = next_reset(L, p, [], deadline, moments=moments)
        if p is not None:
            print("    digit moments on the way: %d" % len(moments))


if __name__ == "__main__":
    modes = {"tails": test_tails, "moments": test_moments, "split": test_split, "words": test_words, "heavy": test_heavy,
             "frozen": frozen,
             "ends": test_ends, "run": run, "clean": test_clean, "law": test_law}
    if len(sys.argv) < 3 or sys.argv[1] not in modes and sys.argv[1] != "chain":
        sys.exit(__doc__)
    if sys.argv[1] == "chain":
        chain([int(z) for z in sys.argv[2].split(",")], int(sys.argv[3]))
        sys.exit()
    modes[sys.argv[1]](float(sys.argv[2]), *map(int, sys.argv[3:]))
