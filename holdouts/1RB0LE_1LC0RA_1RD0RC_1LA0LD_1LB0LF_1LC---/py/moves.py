#!/usr/bin/env python3
"""The complete list of moves between the five modes of 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- (and, in a mirror with
states A and E renamed, of its twin 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---).

A line `stored.rest  MODE  stored.rest  steps` reads: from these cells (the dot is just before the head) the machine comes to
MODE with those cells.  Only tapes with both sides clean are listed (lean/Both.lean).  usage: python3 moves.py
"""
TABLE = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---"
T = {(q, a): (int(t[3 * a]), 1 if t[3 * a + 1] == "R" else -1, "ABCDEF".index(t[3 * a + 2]))
     for q, t in enumerate(TABLE.split("_")) for a in (0, 1) if t[3 * a] != "-"}
# name, state, stored cells (nearest first), cells from the head's cell on
MODES = [("k", 2, (), (0, 1, 1, 0)), ("K", 2, (), (1, 1, 1, 0)), ("P", 2, (0, 0, 0), ()),
         ("D", 3, (0,), (1, 0, 0, 1, 0)), ("E", 4, (0,), (1, 0, 1, 0, 0, 0))]


def clean(x):
    return not any(x[i:i + 3] == (1, 1, 1) or x[i:i + 4] == (0, 0, 1, 1) for i in range(len(x)))


def show(left, right):
    return "".join(map(str, left[::-1])) + "." + "".join(map(str, right))


def moves(name, state, left, right):
    out = []

    def follow(s, l0, l, r0, r, k):
        while True:
            if k:
                for n, q, a, b in MODES:
                    if s == q and l[:len(a)] == a and r[:len(b)] == b:
                        out.append((show(l0, r0), n, show(l, r), k))
                        return
            if not r:
                for b in (0, 1):
                    if clean((r0 + (b,))[1 if name == "K" else 0:]):
                        follow(s, l0, l, r0 + (b,), r + (b,), k)
                return
            if (s, r[0]) not in T:
                out.append((show(l0, r0), "halt", show(l, r), k))
                return
            w, d, t = T[s, r[0]]
            if d > 0:
                s, l, r, k = t, (w,) + l, r[1:], k + 1
            elif l:
                s, l, r, k = t, l[1:], (l[0], w) + r[1:], k + 1
            else:
                for b in (0, 1):
                    if clean(l0 + (b,)):
                        follow(s, l0 + (b,), (b,), r0, r, k)
                return

    follow(state, left, left, right, right, 0)
    return out


if __name__ == "__main__":
    total = 0
    for mode in MODES:
        rows = moves(*mode)
        total += len(rows)
        print(f"{mode[0]}  {show(mode[2], mode[3])}  ({len(rows)} moves)")
        for a, n, b, k in rows:
            print(f"    {a:26} {n}  {b:28} {k}")
    print(total, "moves")
