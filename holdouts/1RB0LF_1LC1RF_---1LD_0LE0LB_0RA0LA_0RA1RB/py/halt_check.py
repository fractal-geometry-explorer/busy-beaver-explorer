"""Where a reset of 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB can halt (empirical).

`lists MAXDIGIT MAXLEN`: runs one reset directly (dsim.c, through reset_check.py) from every list
[1, d2, ..., dk, 1] with 2 <= d <= MAXDIGIT and k-1 <= MAXLEN, and the reset rule of reset_sim.py alongside it
until the rule's first uncovered case.  It counts the lists by whether the machine halts and whether the rule saw a
"bottom park": a phase whose counter runs out on exactly the bounce that eats the leading z, so that the cursor
parks (as Pm) with nothing left of it.  `python3 halt_check.py lists 7 5`: 9,330 lists, 19 halt, every one of
them after a bottom park (540 lists with a bottom park do not halt).

`orbit SECONDS`: follows the orbit from the blank tape with reset_sim.py and lists the smallest margins: the
number of bounces left when the leading z is eaten (a bottom park needs exactly 1).  The margin is the last digit of
the reset's result plus 1; it is above 10^6 from reset 10 on.

`distance N`: for every phase of resets 2..N of the orbit, the counter C and the number u of bounces the phase
would need to eat the leading z (run with an unlimited counter).  A bottom park is C + 1 = u exactly.  Prints the
closest approach, |C + 1 - u| relative to C, and the residues of C + 1 - u mod 2, 3, 4, 9 and 27, which come out
evenly spread: no congruence keeps the orbit away from a bottom park.  `distance 700`: 3,766 phases, closest
|C + 1 - u| / C = 10^-3.30 (reset 485).
"""
import copy
import math
import collections
import itertools
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import reset_sim as S  # noqa: E402


def lists(maxd, maxl):
    import reset_check as RC
    st = collections.Counter()
    bad = []
    for n in range(1, maxl + 1):
        for mid in itertools.product(range(2, maxd + 1), repeat=n):
            ds = [1, *mid, 1]
            try:
                S.reset_runs([[d, 1] for d in mid])
            except S.Odd:
                pass
            bottom = any(e[0] == 'free-empty' for e in S.LAST_EVENTS)
            steps, _ = RC.direct(ds)
            halts = steps == "HALT"
            st[("bottom park" if bottom else "no bottom park", "halts" if halts else "no halt")] += 1
            if halts and not bottom:
                bad.append(ds)
    for k in sorted(st):
        print(k, st[k])
    print("halts without a bottom park:", bad)
    return not bad


def orbit(seconds):
    runs = S.parse("1 4 3")
    t0 = time.time()
    i, marg = 1, []
    while time.time() - t0 < seconds:
        i += 1
        runs, _ = S.simple(runs)
        runs, ph, ev = S.reset_runs(runs[1:-1])
        marg += [(e[1], i) for e in ev if e[0] == 'lead']
    marg.sort()
    print(f"resets 2..{i}: the leading z is eaten {len(marg)} times; smallest margins (margin, reset):")
    print("  ", marg[:12])
    print("margins below 10^k, k = 1..12:", [sum(1 for m, _ in marg if m < 10 ** k) for k in range(1, 13)])


def distance(n):
    big = 10 ** 6000   # far above any counter of resets up to 2,000
    rec = []

    def hook(stack, C):
        ev = []
        try:
            S.run_phase(copy.deepcopy(stack), big, ev)
        except S.Odd:
            rec.append((C, None))
            return
        lead = [e[1] for e in ev if e[0] == 'lead']
        rec.append((C, big - lead[0] + 1 if lead else None))

    S.PHASE_START = hook
    runs = S.parse("1 4 3")
    best, kinds = (0.0, None), collections.Counter()
    mods = {m: collections.Counter() for m in (2, 3, 4, 9, 27)}
    for i in range(2, n + 1):
        runs, _ = S.simple(runs)
        rec.clear()
        runs, ph, ev = S.reset_runs(runs[1:-1])
        for C, u in rec:
            if u is None:
                kinds["leading z not eaten (P-on-P at the end)"] += 1
                continue
            d = C + 1 - u
            kinds["bottom park" if d == 0 else ("parks first" if d < 0 else "eats the leading z")] += 1
            for m in mods:
                mods[m][d % m] += 1
            if d and C > 0 and math.log10(abs(d)) - math.log10(C + 1) < best[0]:
                best = (math.log10(abs(d)) - math.log10(C + 1), i)
    S.PHASE_START = None
    print(f"resets 2..{n}: {sum(kinds.values())} phases:", dict(kinds))
    print(f"closest approach: |C + 1 - u| / (C + 1) = 10^{best[0]:.2f} at reset {best[1]}")
    for m in mods:
        print(f"C + 1 - u mod {m}:", [mods[m][r] for r in range(m)])


if __name__ == "__main__":
    if sys.argv[1] == "distance":
        distance(int(sys.argv[2]))
        sys.exit(0)
    if sys.argv[1] == "lists":
        sys.exit(0 if lists(int(sys.argv[2]), int(sys.argv[3])) else 1)
    orbit(float(sys.argv[2]))
