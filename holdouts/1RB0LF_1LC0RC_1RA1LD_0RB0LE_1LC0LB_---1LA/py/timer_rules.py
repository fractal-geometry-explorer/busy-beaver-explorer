"""The base-4 wall counter 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA as a list of timers, with exact rules.

    python3 -B timer_rules.py random SECONDS [SEED]   the rules against the machine's own sweeps (exact_merges.py) on made-up tapes
    python3 -B timer_rules.py real N                  the same on the real tape, first N merges (N = 6: 15 s)
    python3 -B timer_rules.py start FILE              write the base tape for ../c/timers.cpp

T[j] is the time digit j has left, in cycles: its run is T[j] * 4^(j-1) words, and u(j) = 4^(1-j) is the time of one word.
Between events all times fall at the same speed.  An event happens when a digit z runs out.

Run of z is 1 mod 4    z goes away.  Every time t behind it becomes 4 t.
Run of z is 3 mod 4    z stalls, and with it everything in front.  The digits behind go on living, by these same rules, until
                       the next digit z+1 is used up.  If they lived p cycles, z and z+1 go away, the digit in front of z
                       loses 16/3 p, and every time t behind becomes 16 t.
   front digit too short   If the digit z-1 has less than 16/3 p left, the stall ends when that is used up (after 3/16 of its
                       time).  Then z-1 and z go away, and every time t behind, that of z+1 too, becomes 16 t.
                       If z-1 was itself being used up in a stall further out, that stall goes on with z+1 in its place.
New digits             The run behind the last wall grows as fast as a digit there would shrink.  It is kept as a last digit with
                       negative time.  At the end of a cycle it becomes a digit with positive time.
The small corrections of a few words are in the code.  They decide the next runs mod 4, so they matter.

The rules were found by comparing exact tapes.  They are checked, not proved.  They do not hold for the first few places of the
tape, for a stalled digit whose run is exactly 3, or for a stall that starts within 16 words of the end of a cycle; there the
program stops.
"""
import os, random, sys, time
from decimal import Decimal, getcontext
from fractions import Fraction as Q


class Stop(Exception): pass


def u(j): return Q(4) ** (1 - j)


def evolve(T, i, limit, depth=0, before=Q(0)):
    """Digits i.. live for `limit`.  With depth > 0 the digit i-1 is being used up in front and may end this earlier.
    `before` is the time already lived in this stall.  Returns (time lived, how it ended, extra words for the outer digit)."""
    el, lo = Q(0), i - 1 if depth else i
    while True:
        front = depth and i - 1 < len(T) - 1                             # the last entry is the growing run, never used up
        stop = min(limit - el, T[i - 1]) if front else limit - el
        z = min(range(i, len(T) - 1), key=T.__getitem__, default=None)
        if z is None or T[z] > stop:
            how = "used up" if front and stop == T[i - 1] else "limit"
            for j in range(lo, len(T)): T[j] -= stop
            return el + stop, how, 0
        tx = T[z]; run = (tx + el + before) / u(z); el += tx             # run of z when this frame began
        if run.denominator != 1 or run % 2 == 0 or (z - 1 < lo and run % 4 == 3): raise Stop("place %d" % z)
        m = int(run) % 16
        if not depth and m % 4 == 3 and limit - el < 16 * u(z): raise Stop("end of a cycle")
        for j in range(lo, len(T)): T[j] -= tx
        if m % 4 == 1:
            T[z:] = [4 * t + u(z) for t in T[z + 1:]]
            if z - 1 >= lo: T[z - 1] += 2 * u(z - 1)
            continue
        L, live, extra, gone = T[z - 1], Q(0), 0, 0
        while True:
            t, how, x = evolve(T, z + 2, Q(3, 16) * L - live, depth + 1, live); live += t
            if how != "replaced": break
            m = (m + 4) % 16; extra += x; gone += 1
        if how == "used up":
            n = live / u(z + 1); k = 4 * gone - 11 + (4 * int(n) - 4 * gone + 4) % 12
            T[z - 1] = L - Q(16, 3) * live + (Q(10 + k, 3) + extra) * u(z - 1)
            T[z:] = [16 * t + k * u(z) for t in T[z + 2:]]
        else:
            if run == 3: raise Stop("run 3")
            a, b = (8, 4) if m in (3, 7) else (-40, 0)
            T[z - 1:] = [16 * t + (a - 12 * extra) * u(z) for t in T[z + 1:]]
            if depth and z - 1 < i: return el, "replaced", b
            if z - 2 >= lo: T[z - 2] += b * u(z - 2)


def cycle(T):
    n = len(T) - 1; T[n] += 2 * u(n); T.append(Q(0)); evolve(T, 2, Q(1))
    m = len(T) - 1; T[m] = -T[m] - u(m)


def times(runs): return [Q(10) ** 40] * 2 + [x * u(j) for j, x in enumerate(runs, 2)]


def compare(tape, runs, cycles):
    """Both from the same runs of digits 2..; True if all digits agree after every cycle"""
    import ctypes as C
    n = len(runs) + 1; T = times(runs)
    tape.load([("W0", 0), ("U", 0)] + [("U", x) for x in runs[:-1]] + [("W1", runs[-1])], 1, "E3")
    for _ in range(cycles):
        cycle(T); tape.lib.wc_merge(tape.h, C.c_uint64(10 ** 9), 1)
        if times([tape.get(i)[1] for i in range(2, tape.lib.wc_size(tape.h))])[2:] != T[2:]: return False
    return True


def randomly(seconds, seed):
    from exact_merges import Tape
    tape, t0, c = Tape(), time.time(), {"equal": 0, "different": 0, "stopped": 0}; total = 0
    while time.time() - t0 < seconds:
        R = random.Random(seed); k = R.randint(3, 10); cyc = R.randint(10, 60)
        t = [10 ** 9 + R.randint(0, 999) for _ in range(5)] + [R.choice([R.randint(20, 60), R.randint(60, 3000), R.randint(3000, 10 ** 6)]) for _ in range(k)]
        runs = [4 ** (j - 1) * x + 2 * R.randint(0, 127) + 1 for j, x in enumerate(t, 2)]
        n = len(runs) + 2; runs.append(4 ** (n - 1) * R.randint(1000, 5000) + 4824757)
        try: r = "equal" if compare(tape, runs, cyc) else "different"; total += cyc
        except Stop: r = "stopped"
        c[r] += 1; seed += 1
        if r == "different": print("different: seed", seed - 1)
    print("%d tapes with every length equal after every cycle (%d cycles in all), %d different, %d stopped" % (c["equal"], total, c["different"], c["stopped"]))


def real(count):
    from exact_merges import B, HOME, Tape, merge, steady
    v = [x for _, x in B.base().D[2:-1]]; tape = Tape(); C = 0
    for k in range(1, count + 1):
        v, a = steady(v); T = times(v + [(4608 << 2 * (len(v) + 1)) + HOME]); v, c = merge(tape, v); C += a + c
        for _ in range(c): cycle(T)
        print("merge %d, cycle %d: %s (%d digits)" % (k, C, "every length equal" if T[2:-1] == times(v)[2:] else "DIFFERENT", len(T)), flush=True)


def start(name):
    from exact_merges import B
    getcontext().prec = 45; M = 16 * 3 ** 17
    with open(name, "w") as f:
        for j, (_, x) in enumerate(B.base().D[2:], 2): f.write("%s %d\n" % (Decimal(x) / Decimal(4 ** (j - 1)), x % M))


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["random"] and len(a) > 1: randomly(float(a[1]), int(a[2]) if len(a) > 2 else 0)
    elif a[:1] == ["real"] and len(a) == 2: real(int(a[1]))
    elif a[:1] == ["start"] and len(a) == 2: start(a[1])
    else: print(__doc__)
