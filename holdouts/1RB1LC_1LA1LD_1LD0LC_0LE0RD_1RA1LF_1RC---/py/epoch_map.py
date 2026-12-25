#!/usr/bin/env python3
"""The epoch map of the table 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---.

Three holdouts are this table (up to renaming and mirroring) started from blank tape in another state: A (this
machine), C (1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---, mirrored) and E (1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---).

Words p = 10110, q = 10000, S = 1011, r = 1000.  At the start of an epoch the head is in state D on the leftmost cell of

    0 r q^e1 r q^e2 ... r q^ek  r q^x  r S q^G(j) r S q^G(j-2) ... END

with G = 1, 3, 6, 11, 19, 32, ... (Fibonacci numbers minus 2) and END = "r S S" (j even) or "r S r S" (j odd).
`next_state` gives the state (e1..ek | x, j) at the next epoch.  Observed, not proved: `test` compares it with the
machine, `blank` with the three runs from blank tape, `follow` iterates it with exact integers.

    python3 epoch_map.py blank            # the three runs from blank tape against the map
    python3 epoch_map.py test [n]         # random states against the machine
    python3 epoch_map.py halts            # the halting threshold e >= 2 G(j+2)
    python3 epoch_map.py follow [n]       # iterate until about n stack entries are used up
"""
import random
import re
import sys

M = "1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---"
WORD = {"p": "10110", "q": "10000", "S": "1011", "r": "1000"}
PAT = [0, 1, 0, 0, 0, 1, 0, 0, 0, 0]
F = [3, 5]


def fib(j):
    while len(F) <= j:
        F.append(F[-1] + F[-2])
    return F[j]


def G(j):
    return fib(j) - 2


def table():
    t = {}
    for s in range(6):
        for b in (0, 1):
            g = M[7 * s + 3 * b:7 * s + 3 * b + 3]
            t[2 * s + b] = None if g == "---" else (int(g[0]), 1 if g[1] == "R" else -1, "ABCDEF".index(g[2]))
    return t


def run(cells, state, epochs, limit):
    """Yield (steps, tape string) whenever D is on a new or the leftmost cell and the tape reads 0 r q ..; then 'halt'."""
    pad = 1 << 16
    t = [0] * pad + list(cells) + [0] * pad
    T = table()
    p, s, lo, n = pad, "ABCDEF".index(state), pad, 0
    while n < limit:
        if p <= lo:
            lo = p
            if n and s == 3 and t[p:p + 10] == PAT:
                yield n, "".join(map(str, t[p:])).rstrip("0")
                epochs -= 1
                if not epochs:
                    return
        a = T[2 * s + t[p]]
        if a is None:
            yield n, "halt"
            return
        t[p], d, s = a
        p += d
        n += 1
    yield n, "limit"


def tail(j):
    o = ""
    while j >= 0:
        o += WORD["r"] + WORD["S"] + WORD["q"] * G(j)
        j -= 2
    return o + (WORD["r"] + WORD["S"] * 2 if j == -2 else (WORD["r"] + WORD["S"]) * 2)


def tape(st):
    es, x, j = st
    return "0" + "".join(WORD["r"] + WORD["q"] * e for e in list(es) + [x]) + tail(j)


def parse(s):
    """The state (es, x, j) of a tape, or None if it is not of the form above."""
    pos, bl = 1, []
    while s.startswith(WORD["r"], pos) and not s.startswith(WORD["r"] + WORD["S"], pos):
        m = re.compile("(10000)*").match(s, pos + 4)
        bl.append(len(m[0]) // 5)
        pos = m.end()
    for j in range(0, 60):
        t = tail(j)
        if len(t) > len(s) + 9:
            break
        if s[pos:] == t:
            return bl[:-1], bl[-1], j
    return None


def next_state(st):
    """(kind, epochs, state).  kind 'halt' or 'special' (a coincidence outside the general rule) gives no state."""
    es, x, j = list(st[0]), st[1], st[2]
    s, g, e = sum(es), G(j), es[-1]
    if x > g:
        return "up", 1, ([s + x] + es, x - g - 1, j + 1)
    if x == g:
        return "merge", 1, ([s + x + fib(j + 1)] + es[:-1], e + x + 2, j)
    if x > 0:
        return "down", 1, ([3 * s + x + g - 2] + es, x + G(j - 1) + 3, j - 1)
    if e < g:
        return "carry", 1, ([3 * s - 2 * e + g - 2] + es[:-1] + [e + 1], G(j - 1) + 2, j - 1)
    if e >= 2 * G(j + 2):
        return "halt", 0, None
    if e in (g, g + 1, G(j + 2) - 1, G(j + 2), 2 * G(j + 2) - 1):
        return "special", 0, None
    # several epochs at once, with shapes in between that are not states; note the large new tops 6 s and 28 s
    if e < G(j + 2):
        return "split", 2, ([6 * s - 2 * e + G(j - 1) - 1, s] + es[:-1] + [e + 1], 1, j)
    return "split", 3, ([28 * s - 4 * e - 6 * fib(j) - 1, 2 * s - g - 1, s] + es[:-1] + [e + 1], G(j - 1) + 4, j - 1)


BLANK = {"A": 2911463, "C": 2522276, "E": 184905}           # step at which the run is first of the form above
START = {"A": ([309, 53, 28, 12, 6, 3], 6, 0), "C": ([287, 49, 26, 12, 4, 4], 5, 0), "E": ([49, 26, 12, 4], 5, 1)}


def blank():
    for a in "ACE":
        st, n = None, 0
        for k, s in run([0], a, 99, 12 * 10 ** 6):
            if s == "limit":
                break
            if k == BLANK[a]:
                st = parse(s)
                assert st == START[a], st
            elif st:
                _, _, st = next_state(st)
                assert parse(s) == st, (k, parse(s), st)
                n += 1
        print(f"start {a}: at step {BLANK[a]} the state is {START[a]}; the next {n} epochs agree with the map")


def test(n):
    rnd, seen = random.Random(1), {}
    while sum(seen.values()) < n:
        j = rnd.randint(1, 3)
        x = rnd.choice([0, G(j), rnd.randint(1, G(j)), rnd.randint(1, 2 * G(j) + 5)])
        es = [rnd.randint(2, 12), rnd.randint(2, 12), rnd.choice([rnd.randint(2, 9), rnd.randint(2, 2 * G(j + 2))])]
        kind, k, new = next_state((es, x, j))
        if kind in ("halt", "special"):
            continue
        got = list(run(map(int, tape((es, x, j))), "D", k, 10 ** 8))[-1][1]
        assert got == tape(new), (es, x, j, parse(got), new)
        seen[kind] = seen.get(kind, 0) + 1
    print("agree with the machine:", seen)


def halts():
    for j in (1, 2):
        t = 2 * G(j + 2)
        r = {e: list(run(map(int, tape(([5, 7, e], 0, j))), "D", 3, 10 ** 8))[-1][1] == "halt" for e in range(t - 4, t + 5)}
        assert all(v == (e >= t) for e, v in r.items()), r
        print(f"x = 0, j = {j}: last entry {t - 4}..{t - 1} goes on, {t}..{t + 4} halts")


def follow(n):
    sys.set_int_max_str_digits(10 ** 6)
    for a in "ACE":
        es, x, j = START[a]
        B, s, p, ep = es[::-1], sum(es), 0, 0
        worst, splits, nearest = 0, 0, None
        law = x + fib(j + 1)                                # the counting law of the README, asserted at the end
        while p + 3 < len(B):
            e, exact = B[p], len(B) < n
            if x == 0:
                kind = next_state(([0, e], x, j))[0]
                worst = max(worst, e * 10 ** 6 // (2 * G(j + 2)))
                if kind in ("halt", "special"):
                    print(f"start {a}: {kind} at entry {p}")
                    break
                if kind == "split":
                    splits += 1
                    d = min(abs(e - v) for v in (G(j), G(j) + 1, G(j + 2) - 1, G(j + 2), 2 * G(j + 2) - 1))
                    nearest = d if nearest is None else min(nearest, d)
            if exact or not 0 < x < G(j):
                kind, k, new = next_state(([s - e, e], x, j))
                if exact:
                    B += new[0][:k][::-1]
                    s += sum(new[0][:k])
                if kind == "merge":
                    p += 1
                    s -= e
                    law += e + 1
                elif kind in ("carry", "split"):
                    B[p] += 1
                    s += 1
                    law -= 1
                x, j = new[1], new[2]
                ep += k
            else:                                           # x grows by 2 every two epochs
                m = (G(j) - x + 1) // 2
                x += 2 * m
                ep += 2 * m
        assert x + fib(j + 1) == law + ep
        print(f"start {a}: {p} entries used, epochs ~10^{len(str(ep)) - 1}, level j = {j}, {splits} splits, "
              f"largest e / (2 G(j+2)) = {worst / 1e6:.3f}, closest miss of a special value: {nearest}")


if __name__ == "__main__":
    c = sys.argv[1] if len(sys.argv) > 1 else "blank"
    v = int(sys.argv[2]) if len(sys.argv) > 2 else None
    {"blank": blank, "test": lambda: test(v or 150), "halts": halts, "follow": lambda: follow(v or 3000)}[c]()
