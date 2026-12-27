#!/usr/bin/env python3
"""A safe list of gaps cannot halt before the digits are used up again: the closed set of tapes behind lean/Safe.lean.

A stage of 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB--- ends when the digits are used up: A reads a 0, and right of it are n
ones and one last block of e ones, e even.  The list of gaps is safe if the automaton NEXT of oddgap.py, which reads it from
the far end, ends in the state SAFE.  From such a tape the machine cannot halt before the next stage end.

Two finite automata read the two sides of the head from the far ends towards it (`left`, `right`), and the closure of all
start triples (state, left state, right state) under the machine never contains the halting transition.  It stops at stage
ends.  The left automaton keeps the state of NEXT before the last gap that is 2 mod 3, that gap, and then up to three
irregular items (a gap that is not 2 mod 3, a run of gaps 0, a stretch of gaps that are 2 mod 3 again with their sum mod 6).
The right one keeps the last block, the two before it and at most one even block.  Afterwards both are minimised.

usage: safe.py FILE      write the automata and the set as Lean numbers (../lean/SafeCert.lean, about 30 seconds)
"""
import sys
from collections import deque

from oddgap import NEXT, SAFE
from tokens import TABLE

GAP, ODD, RUN = 8, 5, 3                         # caps on the left: open gap, finished irregular gap, run of gaps 0
OPEN, LAST = 7, 6                               # caps on the right: open block, last finished block
ITEMS = 3                                       # irregular items kept
A = 0


def cap(n, c, m=6):
    """n itself up to c, then only n mod m"""
    return n if n <= c else c - m + 1 + (n - c + m - 1) % m


def finish(near, items, run, gap):
    """the gap next to the head is finished, because a 1 follows"""
    if gap == 0:
        return near, items, cap(run + 1, RUN, 2)
    if run:
        items += (("run", run),)
    if near == "FAR":
        if not items:
            return (0 if gap % 6 == 1 else ("X", gap % 6), ()), (), 0
        near = (("X", 9), ())
    if gap % 3 != 2:
        return near, items + (("odd", cap(gap, ODD)),), 0
    if not items:
        q, last = near
        if last:
            q = NEXT[q][last[0] == 5] if isinstance(q, int) else ("X", q[1], 1)
        return (q, (gap % 6,)), (), 0
    if items[-1][0] == "even":
        return near, items[:-1] + (("even", (items[-1][1] + gap + 1) % 6),), 0
    return near, items + (("even", (gap + 1) % 6),), 0


def left(s, x):
    """states: BLANK, DEAD, or (near, irregular items, run of gaps 0, open gap); near is FAR while the far gap is open, else
    (state of NEXT or a mark for another far gap, last gap mod 6)"""
    if s == "BLANK":
        return ("FAR", (), 0, 0) if x else s
    if s == "DEAD":
        return s
    near, items, run, gap = s
    if x == 0:
        return near, items, run, cap(gap + 1, GAP)
    near, items, run = finish(near, items, run, gap)
    return (near, items, run, 0) if len(items) <= ITEMS else "DEAD"


def right(s, x):
    """states: BLANK, DEAD, ("END", ones), or (parity of the last block of the tape and then finished blocks, open block)"""
    if s == "BLANK":
        return ("END", 1) if x else s
    if s == "DEAD":
        return s
    if s[0] == "END":
        return ("END", cap(s[1] + 1, 3, 2)) if x else ((s[1] % 2,), 0)
    blocks, block = s
    if x:
        return blocks, cap(block + 1, OPEN)
    if len(blocks) > 2:
        blocks = blocks[:-2] + (cap(blocks[-2], 2, 2), blocks[-1])
    blocks += (cap(block, LAST),)
    if len(blocks) > 4:
        if blocks[1] % 2 == 0 or blocks[0]:
            return "DEAD"
        blocks = blocks[:1] + blocks[2:]
    return blocks, 0


def table(f):
    """names and transitions of the reachable states; BLANK is number 0"""
    names, index, nxt = ["BLANK"], {"BLANK": 0}, []
    for s in names:                             # grows while it is read
        row = []
        for x in (0, 1):
            t = f(s, x)
            if t not in index:
                index[t] = len(names)
                names.append(t)
            row.append(index[t])
        nxt.append(row)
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


def orbit(nxt, s, word):
    out = set()
    while s not in out:
        out.add(s)
        s = read(nxt, word, s)
    return out


def lists(ln):
    """left states of the lists with each state of NEXT; of the safe lists with one more gap that is 2 mod 3"""
    zeros = (0,) * 6
    G = [set() for _ in NEXT]
    G[0] = orbit(ln, read(ln, (1, 0)), zeros)
    todo = [(0, s) for s in G[0]]
    while todo:
        q, s = todo.pop()
        for five, g in ((0, 2), (1, 5)):
            q1 = NEXT[q][five]
            new = orbit(ln, read(ln, (1,) + (0,) * g, s), zeros) - G[q1]
            G[q1] |= new
            todo += [(q1, t) for t in new]
    more = set()
    for s in G[SAFE]:
        for g in (2, 5):
            more |= orbit(ln, read(ln, (1,) + (0,) * g, s), zeros)
    return G, more


def ones(rn):
    """right states of 1^e with even e; of 1^n 0 1^e with n a positive multiple of 3"""
    evens = orbit(rn, read(rn, (1, 1)), (1, 1))
    return evens, set().union(*(orbit(rn, read(rn, (0, 1, 1, 1), s), (1, 1, 1)) for s in evens))


SHAPE = {(0, 0): 0, (0, 1): 1, (1, 1): 2, (2, 1): 1, (2, 0): 3, (3, 1): 4, (4, 1): 4, (4, 0): 5, (3, 0): 6}


def shapes(rn):
    """0 blank, 1 odd ones, 2 even ones, 3 = 0 1^e, 4 = 1^n 0 1^e, 5 = 0 1^n 0 1^e, 6 = 0 0 1^e (n >= 1, e even), 9 anything"""
    tag, todo = {0: 0}, [0]
    while todo:
        s = todo.pop()
        for x in (0, 1):
            t, n = SHAPE.get((tag[s], x), 9), rn[s][x]
            if tag.get(n, t) != t:
                t = 9
            if tag.get(n) != t:
                tag[n] = t
                todo.append(n)
    return [tag[s] for s in range(len(rn))]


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


def certificate():
    ls, ln = table(left)
    rs, rn = table(right)
    G, more = lists(ln)
    evens, threes = ones(rn)
    lflag = [s == "BLANK" or s != "DEAD" and s[3] > 0 for s in ls]          # the nearest cell is a 0
    rflag = [t if t > 4 and t < 9 else 0 for t in shapes(rn)]               # stage ends
    starts = {(A, l, rn[r][0]) for l in G[SAFE] for r in threes} | {(A, l, read(rn, (0, 0), r)) for l in more for r in evens}
    S = closure(ln, rn, starts, lambda q, l, r: q == A and (rflag[r] == 5 or rflag[r] == 6 and lflag[l]),
                lambda c: "DEAD" in (ls[c[1]], rs[c[2]]))
    print(len(ls), "x", len(rs), "states,", len(S), "triples, no halt")
    size = None
    while size != (len(ln), len(rn)):
        size = len(ln), len(rn)
        for side in (1, 2):
            rows = {}
            for c in S:
                rows.setdefault(c[side], []).append((c[0], c[3 - side]))
            if side == 1:
                col, ln, lflag = minimise(ln, rows, lflag)
                S = {(q, col[l], r) for q, l, r in S}
            else:
                col, rn, rflag = minimise(rn, rows, rflag)
                S = {(q, l, col[r]) for q, l, r in S}
    print("minimised:", len(ln), "x", len(rn), "states,", len(S), "triples")
    return ln, rn, S, lflag


def pack(values, bits):
    n = 0
    for i, v in enumerate(values):
        n |= int(v) << (bits * i)
    return hex(n)


def members(s, n):
    return pack([i in s for i in range(n)], 1)


def lean(path):
    ln, rn, S, zero = certificate()
    nl, nr = len(ln), len(rn)
    assert max(nl, nr) <= 256
    G, more = lists(ln)
    evens, threes = ones(rn)
    live = 0
    for q, l, r in S:
        live |= 1 << ((q * nr + r) * nl + l)
    out = ["/-! The two automata and the closed set of `Safe.lean`, as numbers.  Generated by `py/safe.py`; do not edit. -/", "",
           "namespace H70273"]
    for name, value, text in (
            ("nL", nl, "Number of left states."), ("nR", nr, "Number of right states."),
            ("tL", pack([s for row in ln for s in row], 8), "Left transitions: byte `2 * s + x` is the state after `s` reads `x`."),
            ("tR", pack([s for row in rn for s in row], 8), "Right transitions."),
            ("live", hex(live), f"The set, {len(S)} triples: bit `(q * nR + r) * nL + l` for the triple `(q, l, r)`."),
            ("zeroL", pack(zero, 1), "Left states whose nearest cell is a 0."),
            ("tagR", pack(shapes(rn), 4), "The shape of the right tape, 4 bits for each right state (`Shape`)."),
            ("lists", pack([s in g for g in G for s in range(256)], 1),
             "Left states of the lists with state `q` of the gap automaton, 256 bits for each `q`."),
            ("more", members(more, nl), "Left states of the safe lists with one more gap that is 2 mod 3."),
            ("evens", members(evens, nr), "Right states of `1^e`, `e` even."),
            ("threes", members(threes, nr), "Right states of `1^n 0 1^e`, `n` a positive multiple of 3 and `e` even.")):
        out += ["", f"/-- {text} -/", f"def {name} : Nat := {value}"]
    with open(path, "w") as f:
        f.write("\n".join(out + ["", "end H70273", ""]))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    lean(sys.argv[1])
