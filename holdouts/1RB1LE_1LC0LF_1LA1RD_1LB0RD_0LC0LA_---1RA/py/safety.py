#!/usr/bin/env python3
"""Regular lists are safe: from a reset with a regular list 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA cannot halt before
the next reset.

A reset is a frame (L, p, []) with odd p >= 7: A reads a 0 and nothing but p ones is right of it.  The list L is regular if
its nonzero gaps are 3 mod 4 with multiples of 4 gaps 0 between them, before the first and after the last; one more gap 0 is
allowed at the far left end.

The proof is a closed tape language.  Two finite automata read the two sides of the head from the far ends towards it
(`left`, `right`), and the closure of all start triples (state, left automaton state, right automaton state) under the
machine never contains the halting transition.  It stops at resets and at the frames (g :: L, 3, []) with g >= 6, from
which the machine runs for ever.  The left automaton keeps the last gap, the one before it, the runs of gaps 0 before
them, and at most one irregularity further left; the right one keeps the last blocks, the first block E while it is
near, and at most one block that is 2 mod 4.  Afterwards both automata are minimised.

usage: safety.py lean FILE      write the automata and the set as Lean numbers (a few seconds)
       safety.py test SECONDS   random regular lists, token by token: no halt before the next reset
"""
import random
import sys
import time
from collections import deque

from tokens import TABLE, Halt, step

RUN, GAP, BLOCK, LAST = 8, 10, 9, 13            # caps while a token is open: run of gaps 0, gap, block, first block E
RUN2, GAP2, BLOCK2 = 6, 5, 6                    # caps once it is finished
WINDOW = 3                                      # finished blocks kept on the right
A = 0


def cap(n, c):
    """n itself up to c, then only n mod 4"""
    return n if n <= c else c - 3 + (n - c + 3) % 4


def left(s, x):
    """states: BLANK, DEAD, or (irregularity, last finished gap or (), run of gaps 0, open gap, still the first gap?)"""
    if s == "BLANK":
        return (0, (), 0, 0, 1) if x else s
    if s == "DEAD":
        return s
    bad, last, run, gap, first = s
    if x == 0:
        return (bad, last, run, cap(gap + 1, GAP), first)
    if gap == 0:
        return (bad, last, cap(run + 1, RUN), 0, first)
    if last:
        run0, gap0 = last
        if run0 % 4 == 0 and gap0 % 4 == 3:
            bad = bad and bad[:2] + (0,)
        elif bad == (0, 0, 1) and (run0 % 4, gap0 % 4) == (2, 3):
            bad = (2, 3, 0)                     # 0^(4a) 4b and then 0^(4c+2) 4d+3 count as one irregularity
        elif bad:
            return "DEAD"
        else:
            bad = (run0 % 4, gap0 % 4, 1)
    run -= first and run % 4 == 1
    return (bad, (cap(run, RUN2), cap(gap, GAP2)), 0, 0, 0)


def right(s, x):
    """states: BLANK, DEAD, ("E", ones), or (E or 0, block 2 mod 4 seen?, last blocks, open block)"""
    if s == "BLANK":
        return ("E", 1) if x else s
    if s == "DEAD":
        return s
    if s[0] == "E":
        return ("E", cap(s[1] + 1, LAST)) if x else (s[1], 0, (), 0)
    e, two, last, block = s
    if x:
        return (e, two, last, cap(block + 1, BLOCK))
    last += (cap(block, BLOCK2),)
    if len(last) > WINDOW:
        if e % 4 or last[0] % 4 not in (1, 2) or (last[0] % 4 == 2 and two):
            return "DEAD"
        two |= last[0] % 4 == 2
        last = last[1:]
    if len(last) == WINDOW and e % 4 == 0:
        e = 0
    return (e, two, last, 0)


def table(f):
    """names and transitions of the reachable states; BLANK is number 0"""
    names, index, nxt = ["BLANK"], {"BLANK": 0}, []
    for s in names:                             # grows while it is read
        nxt.append([])
        for x in (0, 1):
            t = f(s, x)
            if t not in index:
                index[t] = len(names)
                names.append(t)
            nxt[-1].append(index[t])
    return names, nxt


def preds(nxt):
    p = [[] for _ in nxt]
    for s, row in enumerate(nxt):
        for x in (0, 1):
            p[row[x]].append((x, s))
    return p


def read(nxt, word, s=0):
    for x in word:
        s = nxt[s][x]
    return s


def regular(nxt):
    """left states of the regular lists, and of those that end in a gap 4d + 3 (the tape of a gap g is a 1 and then g
    cells 0, from the far end)"""
    G = {0, nxt[0][1]}
    H = set()
    while True:
        n = len(G) + len(H)
        H |= {read(nxt, (1, 0, 0, 0), s) for s in G} | {read(nxt, (0,) * 4, s) for s in H}
        G |= H | {read(nxt, (1,) * 4, s) for s in G}
        if len(G) + len(H) == n:
            return G, H


def closure(ln, rn, starts, stop, dead):
    lp, rp = preds(ln), preds(rn)
    seen = set(starts)
    todo = deque(seen)
    while todo:
        q, l, r = todo.popleft()
        for x, r1 in rp[r]:
            t = TABLE[q, x]
            assert t, "a halt"
            w, d, q1 = t
            if d == 1:
                new = [(q1, ln[l][w], r1)]
            else:
                new = [(q1, l1, rn[rn[r1][w]][y]) for y, l1 in lp[l]]
            for c in new:
                if c not in seen and not stop(*c):
                    assert not dead(c), "outside the automata"
                    seen.add(c)
                    todo.append(c)
    return seen


def minimise(nxt, rows, flag):
    """merge states with the same row of the set, the same flag and equivalent successors; the state 0 stays 0"""
    ids = {}
    col = [ids.setdefault((flag[s], frozenset(rows.get(s, ()))), len(ids)) for s in range(len(nxt))]
    while True:
        n, ids = len(ids), {}
        col = [ids.setdefault((col[s], col[a], col[b]), len(ids)) for s, (a, b) in enumerate(nxt)]
        if len(ids) == n:
            break
    new, fl = [None] * n, [None] * n
    for s, (a, b) in enumerate(nxt):
        new[col[s]], fl[col[s]] = [col[a], col[b]], flag[s]
    return col, new, fl


def ones(p):
    """the class of a tape of p ones: p up to 6, 7 for odd and 8 for even p >= 7"""
    return p if p < 7 else 7 + (p + 1) % 2


def certificate():
    ls, ln = table(left)
    rs, rn = table(right)
    bar = {p: read(rn, (1,) * p + (0,)) for p in range(3, 40, 2)}
    reset = {r for p, r in bar.items() if p >= 7}
    loop = {l for l, s in enumerate(ls) if isinstance(s, tuple) and s[3] >= 6 and s[3] % 4 == 2}
    starts = {(A, l, r) for l in regular(ln)[0] for r in reset}

    def stop(q, l, r):
        return q == A and (r in reset or (r == bar[3] and l in loop))

    S = closure(ln, rn, starts, stop, lambda c: "DEAD" in (ls[c[1]], rs[c[2]]))
    print(len(ls), "x", len(rs), "states,", len(S), "triples, no halt")
    lflag = [l in loop for l in range(len(ls))]
    rflag = [0 if s == "BLANK" else ones(s[1]) if s[0] == "E" else 11 if r in reset else 10 if r == bar[3] else 9
             for r, s in enumerate(rs)]
    size = None
    while size != (len(ln), len(rn)):
        size = len(ln), len(rn)
        rows = {}
        for q, l, r in S:
            rows.setdefault(l, []).append((q, r))
        col, ln, lflag = minimise(ln, rows, lflag)
        S = {(q, col[l], r) for q, l, r in S}
        rows = {}
        for q, l, r in S:
            rows.setdefault(r, []).append((q, l))
        col, rn, rflag = minimise(rn, rows, rflag)
        S = {(q, l, col[r]) for q, l, r in S}
    print("minimised:", len(ln), "x", len(rn), "states,", len(S), "triples")
    return ln, rn, S, lflag, rflag


def zeros(ln):
    """a lower bound for the gap next to the head, by left state"""
    z = [9] * len(ln)
    z[0] = 0
    while True:
        old = z[:]
        for s, (a, b) in enumerate(ln):
            z[b] = 0
            if s:
                z[a] = min(z[a], z[s] + 1)
        if z == old:
            return z


def pack(values, bits):
    n = 0
    for i, v in enumerate(values):
        n |= int(v) << (bits * i)
    return hex(n)


def lean(path):
    ln, rn, S, lflag, rflag = certificate()
    assert max(len(ln), len(rn)) <= 256
    nl, nr = len(ln), len(rn)
    live = 0
    for q, l, r in S:
        live |= 1 << ((q * nr + r) * nl + l)
    G, H = regular(ln)
    out = [("nL", nl, "Number of left states."),
           ("nR", nr, "Number of right states."),
           ("tL", pack([s for row in ln for s in row], 8), "Left transitions: byte `2 * s + x` is the state after `s` reads `x`."),
           ("tR", pack([s for row in rn for s in row], 8), "Right transitions."),
           ("live", hex(live), "The set: bit `(q * nR + r) * nL + l` for the triple `(q, l, r)`."),
           ("regs", pack([l in G for l in range(nl)], 1), "Left states of the regular lists."),
           ("regs3", pack([l in H for l in range(nl)], 1), "Those of the lists with a gap `4d + 3` next to the head."),
           ("loops", pack(lflag, 1), "Left states whose nearest gap is at least 6, used for the endless loop."),
           ("gapL", pack(zeros(ln), 4), "A lower bound for the nearest gap, 4 bits for each left state."),
           ("onesR", pack([min(f, 9) for f in rflag], 4),
            "The number of ones in the class of `onesCls`, 4 bits for each right state, 9 for tapes that are not only ones."),
           ("resets", pack([f == 11 for f in rflag], 1), "Right states of `0 1^p` with odd `p ≥ 7`."),
           ("threes", pack([f == 10 for f in rflag], 1), "Right state of `0 1^3`.")]
    with open(path, "w") as f:
        f.write("/-! The automata and the closed set of `Safety.lean`, as numbers.  Generated by `py/safety.py`; do not edit.\n"
                f"{len(S)} triples. -/\n\nnamespace H5088.Cert\n")
        for name, value, text in out:
            f.write(f"\n/-- {text} -/\ndef {name} : Nat := {value}\n")
        f.write("\nend H5088.Cert\n")


def random_regular():
    L = [0] * (4 * random.choice((0, 0, 1, 2)) + random.randint(0, 1))
    for _ in range(random.randint(0, 5)):
        L.append(3 + 4 * int(random.expovariate(1)))
        L += [0] * (4 * int(random.expovariate(1)))
    return L


def test(seconds):
    t0, n, cut, loops = time.time(), 0, 0, 0
    while time.time() - t0 < seconds:
        L, p, R = random_regular(), random.randrange(7, 25, 2), []
        start = L[:], p
        n += 1
        for _ in range(5000):
            try:
                p = step(L, p, R)
            except Halt:
                sys.exit(f"halt from {start}")
            if not R and p >= 7:
                assert p % 2
                break
            if not R and p == 3 and L and L[-1] >= 6:
                loops += 1
                break
        else:
            cut += 1
    print(f"{n} regular lists, no halt before the next reset; {loops} ended in the endless loop, {cut} were cut off")


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("lean", "test"):
        sys.exit(__doc__)
    if sys.argv[1] == "lean":
        lean(sys.argv[2])
    else:
        test(float(sys.argv[2]))
