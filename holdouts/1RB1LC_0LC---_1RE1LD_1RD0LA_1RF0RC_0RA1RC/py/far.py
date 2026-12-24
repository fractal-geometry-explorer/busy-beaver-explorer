"""The list of counters followed by the proved trip rules, with closed-form jumps over the drain steps.

usage: python3 holdouts/MACHINE/py/far.py run EXPONENT          the machine's own run, 10^EXPONENT trips
       python3 holdouts/MACHINE/py/far.py random SEED COUNT     `trip` against one trip of the machine
       python3 holdouts/MACHINE/py/far.py starts SIZE EXPONENT  every start `4; s:a t:b` with a, b up to SIZE
(from the repository root)

The tape at a visit of the left end is `a0; s1:a1 ... sk:ak` (README).  `trip` is the whole trip table, with any
number of empty counters on the way (lean/Drain.lean, "Any number of empty counters"): from the turn back to the
left end the empty counters are treated from the far one to the near one, refilled if the head comes back on a 1 and
closed if it comes back on `0 0`, and each kind sends the head on in the other way.

The separators are a binary number V, separator j with weight 2^(j-1).  A drain step takes 1 from V and one copy from
the counter at the lowest 1, so the number of drain steps up to the next other trip, or up to the next counter that
runs out, is known in closed form.  All integers are exact.
"""
import os
import random
import sys
from collections import Counter
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def trim(L):
    while L and L[-1] == [0, 0]:
        L.pop()
    return L


def trip(a0, L):
    """One trip.  (kind, a0, list), or (reason, None, None) for a list the rules do not cover."""
    L = [list(x) for x in L]
    i = 0
    while i < len(L) and L[i][0] == 0:
        i += 1
    gaps = [j for j in range(i) if L[j][1] == 0]
    pairs = [j for j in gaps if j + 1 in gaps]
    if pairs:
        j = pairs[0]
        if j + 2 < len(L) and L[j + 2][0] == 0 and L[j + 2][1] > 0:
            return "halt", None, None                # C comes to `0 0 0 0 1` (halts_two_empty)
        return "neighbours empty, not covered", None, None
    kind = []
    if i == len(L):                                  # the right end
        L.append([1, 1])
        back1 = False
    elif gaps and gaps[-1] == i - 1:                 # the turn at a gap in front of a separator 1
        back1 = False                                # it is closed like a gap met on `0 0`
        if L[i][1] == 0:
            return "empty behind 1", None, None
    else:
        if L[i][1] == 0:
            return "empty behind 1", None, None
        L[i][0], back1 = 0, True
        L[i][1] -= 1
    for j in range(i):
        L[j][0] = 1
    wall = 0                                         # copies the wall gives or gets on the way
    for e in reversed(gaps):
        p = e - 1                                    # the counter that gives or takes: skip one-copy counters
        while p >= 0 and L[p][1] == 1 and not (p == e - 1 and p - 1 in gaps and not back1):
            p -= 1
        if p >= 0 and p in gaps:
            return "one-copy counters between two gaps", None, None
        ones = e - 1 - p
        c = L[e + 1][1] if e + 1 < len(L) else None
        if c is None:
            return "gap at the end", None, None
        if back1:                                    # refill
            kind.append("refill")
            if p < 0:
                wall -= 1
            else:
                L[p][1] -= 1
            if ones == 0:
                L[e] = [1, 2]
                L[e + 1][0] = 0
            else:
                L[p + 1:e + 2] = [[1, 2], [0, 0]] + [[1, 1]] * (ones - 1) + [[1, c + 1]]
        else:                                        # close
            kind.append("close")
            if ones == 0:
                if p < 0:
                    wall += c
                    del L[e:e + 2]
                else:
                    L[p][1] += c
                    del L[e:e + 2]
            else:
                L[e - 1:e + 2] = [[1, c + 1]]
        back1 = not back1
        L = [list(x) for x in L]
    if back1:
        return ("+".join(kind) or "drain"), a0 + wall + 2, trim(L)
    if not L or L[0][1] == 0:
        return "short wall before an empty counter", None, None
    L[0][0] = 0
    L[0][1] -= 1
    return ("+".join(kind) or "overflow"), 2, trim([[1, a0 + wall + 1]] + L)


def drains(L, cap):
    """The number of drain steps before the next other trip or up to the next counter that runs out, applied to L."""
    V = sum(1 << j for j, x in enumerate(L) if x[0])
    n = min(V, cap)
    for j, x in enumerate(L):
        if x[0] == 0 and x[1] == 0:
            n = min(n, V % (1 << (j + 1)))
            break
        v = V - ((V - (1 << j)) % (1 << (j + 1)))
        if v > 0 and x[1] > 0:
            n = min(n, V - v + 1 + ((x[1] - 1) << (j + 1)))
        elif v > 0:                                  # empty behind a separator 1
            n = min(n, V - v)
    W = V - n
    for j, x in enumerate(L):
        x[1] -= ((V + (1 << j)) >> (j + 1)) - ((W + (1 << j)) >> (j + 1))
        x[0] = W >> j & 1
        assert x[1] >= 0
    return n


def follow(a0, L, limit, near=None, most=10 ** 9):
    L = [list(x) for x in L]
    t, kinds = 0, Counter()
    while t < limit:
        n = drains(L, limit - t)
        t += n
        a0 += 2 * n
        kinds["drain"] += n
        trim(L)
        if near is not None and n:
            for j in range(1, len(L)):               # a counter has run out: its left neighbour
                if L[j][1] == 0 and L[j][0] == 0 and L[j - 1][0] == 1 and j + 1 < len(L):
                    near.append((L[j - 1][1], t, j + 1, len(L), L[j + 1][0]))
        if t >= limit:
            break
        kind, b0, M = trip(a0, L)
        if b0 is None:
            return kind, t, a0, L, kinds
        kinds[kind] += 1
        a0, L = b0, M
        t += 1
        most -= 1
        if most == 0:                                # far more events than a growing list has: a regular run
            return "events without end", t, a0, L, kinds
    return "running", t, a0, L, kinds


def random_check(seed, count):
    from lists import render, run
    rnd, C, ex = random.Random(seed), Counter(), {}
    for _ in range(count):
        a0 = rnd.randint(2, 9)
        L = [[int(rnd.random() < 0.25), rnd.choice([0, 0, 1, 1, 2, 3, 4, 5])] for _ in range(rnd.randint(1, 8))]
        if L[-1] == [0, 0] or [1, 0] in L:           # an empty counter behind 1 reads as a copy; it never arises
            continue
        kind, b0, M = trip(a0, L)
        raw = next(iter(run(a0, L, 200000, 1)), None)
        if b0 is None:
            key = (kind, "raw " + (raw[0] if raw else "none"))
        else:
            good = raw and raw[0] == "visit" and raw[2] == b0 and trim([list(x) for x in raw[3]]) == M
            key = (kind if kind in ("drain", "overflow") else f"{kind.count('+') + 1} gaps", "agrees" if good else "MISMATCH")
        C[key] += 1
        ex.setdefault(key, (a0, L, (b0, M), raw))
    for key in sorted(C):
        print(C[key], *key, "| e.g." + str(ex[key])[:230] if "MISMATCH" in key or "raw" in key[1] else "")


def one_start(arg):
    a, b, s, t, limit = arg
    kind, n, _, L, kinds = follow(4, [[s, a], [t, b]], limit, most=6000)
    raw = None
    if kind == "halt" and n < 400:                   # on the machine itself, from the start
        from lists import run
        for raw in run(4, [[s, a], [t, b]], 2 * 10 ** 5):
            pass
    return kind, n, (s, a, t, b), raw and raw[0], sum(v for k, v in kinds.items() if "+" in k)


def main():
    cmd = sys.argv[1]
    if cmd == "random":
        random_check(int(sys.argv[2]), int(sys.argv[3]))
    elif cmd == "run":
        near = []
        kind, t, a0, L, kinds = follow(4, [], 10 ** int(sys.argv[2]), near)
        print(kind, "after", t if t < 10 ** 15 else f"10^{len(str(t)) - 1}", "trips;", len(L), "counters")
        print({k: v for k, v in kinds.items() if k != "drain"})
        near = sorted(set(near))
        for e in (4, 6, 9, 20, 50):
            late = [x for x in near if x[1] >= 10 ** e]
            if late:
                print(f"from trip 10^{e}: smallest left neighbour", late[0][0], " sum of 1/size %.2g" % sum(1 / x[0] for x in late))
        print("smallest left neighbours of a counter that has run out (copies, trip, place, of):")
        for x in near[:14]:
            print("  ", x[0], "at trip", x[1] if x[1] < 10 ** 15 else f"~10^{len(str(x[1])) - 1}", "place", x[2], "of", x[3])
        if t <= 10 ** 9:
            print("END a0=%d" % a0, " ".join(f"{s}:{b}" for s, b in L))
    else:
        size, limit = int(sys.argv[2]), 10 ** int(sys.argv[3])
        todo = [(a, b, s, t, limit) for a in range(1, size + 1) for b in range(1, size + 1) for s in (0, 1) for t in (0, 1)]
        with Pool() as pool:
            res = pool.map(one_start, todo, chunksize=8)
        print(len(res), "starts", dict(Counter(r[0] for r in res)))
        ends = sorted(r for r in res if r[0] != "running")
        print("by decade", sorted(Counter((r[0], len(str(r[1])) - 1) for r in ends).items()))
        print("halts before trip 400 run on the machine:", dict(Counter(r[3] for r in res if r[3])))
        print("starts with a trip that meets two or more gaps:", sum(r[4] > 0 for r in res))
        for r in sorted(ends, key=lambda r: -r[1])[:4]:
            print("late", r[0], r[1], r[2])


if __name__ == "__main__":
    main()
