"""The left end of the base-4 wall counter 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA: how it can halt, and how far it does not.

cases     Every tape [0]S [1]W0 [a]W0 [b]W0 [c]W0 + huge runs with a, b, c small (they run out within about two cycles) is run
          until only huge runs are left.  Prints the ones that halt.
inner     The same for two or three small runs in the middle of the tape, between huge ones: all gaps near zero that matter,
          for every residue of the first run.
follow    The leftmost digits of a saved exact state are followed alone.  The digits below them are replaced by zero digits with
          huge runs, made new after every cycle, so they never run out.  Whole cycles are done at once while every run moves
          by a constant.  When a digit runs out, a neighbour can only gain from it (up to a small constant), so the last kept
          digit lives at least as long as its run says, and everything left of it is exact as long as it lives.  When it is
          the next to run out it is dropped.
residues  follow, and print the first runs mod 64 and the gap c - 16a - 11 whenever they change.
check     follow from py/state_3.55e38.json, against the exact state py/state_4.79e63.json.

One cycle is two overflows: from the top [0]S [1]W0 with only W0 walls to the next such tape.  Digit i (from the left, S is 0)
loses 4^(i-1) words per cycle; run/4^(i-1) is its life, in cycles.  The tapes are run by cmacro.py, exactly.

usage: python3 leftend.py cases | inner | check | follow [G] | residues      (about 2 min, 2 min, 1 min, 5 min, 10 min)
"""
import multiprocessing as mp
import sys
import time

import forecast as F
C = F.C
TOP = [("S", 0), ("W0", 1)]
HUGE = 10 ** 9


def setup():
    C.load(F.CONFIGS[F.M1][0], "main")
    for a in range(1, 8):           # read every block 1^a 0^b as a wall, so that the run does not stop at a rare one
        for b in range(1, 24):
            if (a, b) != (2, 1) and [(a, b)] not in C.SPEC.shapes.values():
                C.SPEC.shapes["X%d_%d" % (a, b)] = [(a, b)]
    C.SPEC.order = sorted(C.SPEC.shapes.items(), key=lambda kv: -len(kv[1]))


def cycle(top, big):
    """run the digits `top` over fresh filler to the next tape of the form TOP + W0 walls; its kept digits, or None (halt)"""
    st = (False, top + [("W0", big + 1 + 2 * i) for i in range(3)], big + 1, "E")
    cyc = C.Cycles()
    C.LEVEL[0] = 0
    t = time.time()
    while time.time() - t < 600:
        new, steps, n = C.advance(st)
        if steps is None:
            assert new[1][0] == "halt", new
            return None
        C.Cycles.add(cyc, C.LAST[0], st, steps, n)
        grew = len(new[1]) > len(st[1])
        st = new
        r = cyc.try_skip(st)
        if r:
            st = r[0]
        if grew and st[1][:2] == TOP and all(w == "W0" for w, _ in st[1][2:]):
            return st[1][:next(i for i, (_, k) in enumerate(st[1]) if k > big // 2)]
    raise TimeoutError(top)


def life(d, i):
    return d[i][1] // 4 ** (i - 1)


def fate(top):
    """run a tape with some small runs until they are gone"""
    for n in range(60):
        top = cycle(top, 10 ** 60)
        if top is None:
            return "halts", n
        if min(k for _, k in top[2:]) > HUGE:
            return "goes on", n
    return "still small after 60 cycles", n


def one(runs):
    return runs, fate(TOP + [("W0", k) for k in runs])


def table(tapes):
    t, count, halts = time.time(), {}, []
    with mp.Pool(4, setup) as pool:
        for runs, (res, n) in pool.imap_unordered(one, tapes, chunksize=4):
            count[res] = count.get(res, 0) + 1
            if res == "halts":
                halts.append(tuple(k for k in runs if k < HUGE))
    print(f"{len(tapes)} tapes: {count} ({time.time() - t:.0f} s)")
    print("halting (small runs):", sorted(halts))


def follow(top, limit=float("inf"), each=None):
    """merges (cycle, index, exact digits left), the cycle reached and the digits left; a halt raises"""
    big, n, merges = 10 ** (len(str(4 ** len(top))) + 40), 0, []
    while len(top) > 5 and n < limit:
        if each:
            each(n, top)
        lives = [(life(top, i), i) for i in range(2, len(top))]
        if min(lives)[1] == len(top) - 1 and min(lives)[0] < 8:
            top = top[:-1]
            continue
        new = cycle(top, big)
        assert new, ("HALT", n, top)
        n += 1
        if len(new) == len(top):
            moved = [b[1] - a[1] for a, b in zip(top, new)]
            if not each and cycle(new, big) == [(w, r + m) for (w, r), m in zip(new, moved)]:
                k = min(r // -m for (_, r), m in zip(new, moved) if m < 0) - 6
                if k > 0:
                    new = [(w, r + k * m) for (w, r), m in zip(new, moved)]
                    n += k
        elif len(new) < len(top):
            merges.append((n, min(lives)[1], len(new) - 3, [life(top, i) for i in (2, 3, 4)]))
        top = new
    return merges, n, top


def saved(name, g):
    """the first g digits of a saved state at the first tape of the form TOP + W0 walls"""
    st = F.load_state(F._p(F.M1, name))[0]
    d = st[1][:g]
    big = 10 ** (len(str(4 ** g)) + 40)
    return cycle(d, big)


def main():
    sys.setrecursionlimit(100000)
    cmd = sys.argv[1]
    h, big = (10 ** 20 + 1, 10 ** 30 + 1), 10 ** 10 + 1
    if cmd == "cases":
        table([(a, b, c) + h for a in (1, 3, 5, 7) for b in range(1, 34, 2) for c in range(1, 130, 2)])
        print("second run huge:")
        return table([(a, big + 2 * q, c) + h for a in (1, 3, 5, 7) for q in range(4) for c in range(1, 130, 2)])
    if cmd == "inner":
        top = 10 ** 12 + 1
        print("two neighbours a, 4a+d:")
        table([(top, a, 4 * a + d) + h for a in range(17, 49, 2) for d in range(-65, 97, 2)])
        print("a, huge, 16a+d:")
        table([(top, a, big, 16 * a + d) + h for a in range(17, 33, 2) for d in range(-201, 201, 2)])
        print("three neighbours a, 4a+d, 16a+e:")
        return table([(top, a, 4 * a + d, 16 * a + e) + h for a in range(17, 33, 2) for d in range(-33, 65, 8)
                      for e in range(-65, 129, 8)])
    setup()
    if cmd == "check":
        want = saved("state_4.79e63.json", 30)

        def each(n, top):
            if top[2:-1] == want[2:len(top) - 1]:
                print(f"after {n} cycles: all {len(top) - 3} exact digits are those of the exact state at 4.79*10^63 steps")
        merges, n, top = follow(saved("state_3.55e38.json", 34), 400, each)
        return print(f"{len(merges)} merges in {n} cycles")
    if cmd == "residues":
        global cycle
        plain, seen = cycle, set()

        def cycle(top, big):
            r = [k for _, k in top[2:]]
            key = (r[0] % 64, r[2] % 64, r[2] - 16 * r[0] - 11) if len(r) > 5 else None
            if key and key not in seen:
                seen.add(key)
                print(f"{len(r)} digits, first runs mod 64: {[k % 64 for k in r[:8]]}, gap {key[2]:.3g}", flush=True)
            return plain(top, big)
        follow(saved("state_4.79e63.json", 42))
        return
    top = saved("state_4.79e63.json", int(sys.argv[2]) if len(sys.argv) > 2 else 42)
    merges, n, top = follow(top)
    print(f"no halt in {n:.4g} cycles, {len(merges)} merges")
    for q in merges:
        print(f"  cycle {q[0]:.6g}: digit {q[1] - 1} runs out; {q[2]} exact digits; lives of the first three {[float('%.3g' % x) for x in q[3]]}")


if __name__ == "__main__":
    main()
