#!/usr/bin/env python3
"""Counter-level engine for 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB.

Model (checked against direct simulation, see check mode):
  At every turnaround the tape is   W 1^N C>0 0...   where W (the "word") is
  everything left of the block of ones and ends with a 0 at a fixed cell b.
  A turnaround-to-turnaround step ("turn") changes only W near its right end,
  adds 3 to N, and its effect on W depends on N only through N mod 6
  (the block is crossed by the proved sweeps `hole` and `run_left`).

  W is cut into 3-cell blocks aligned so that the last block ends at b.
  Run(k, suffix, ph) runs turns as long as none of them reads a cell left of
  the last k blocks, memoized on (suffix, ph).  It is computed from Run(k-1)
  plus the single turns that reach block k (simulated cell by cell).

Steps: a turn's step count is exactly linear in N for fixed (W, N mod 6):
  6*steps = d*N + e, measured by simulating the turn at two block lengths.
Stats of a run of n turns starting at block length N0:  6*steps = A*N0 + B.
"""
import sys, time, json, hashlib

sys.setrecursionlimit(100000)

# machine 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB ; states A..F = 0..5
TW = [[1, 1], [1, 0], [1, 1], [0, 1], [1, 0], [None, 0]]
TM = [[1, -1], [1, -1], [-1, 1], [-1, -1], [1, 1], [None, -1]]
TS = [[1, 3], [2, 4], [0, 4], [5, 0], [1, 1], [None, 1]]

NS_BASE = 30


class Halt(Exception):
    pass


class Escape(Exception):
    pass


def ns_for(ph):
    n = NS_BASE
    while n % 6 != ph:
        n += 1
    return n


def raw_turn(cells, Ns, maxsteps=10**7):
    """cells: list of 0/1 (the suffix of W, left of it unknown).
    Start: cells + 1^Ns, head on the 0 right after the ones, state C.
    Returns (newcells, steps, newN). Raises Escape if a cell left of
    `cells` would be read, Halt(info) on halting."""
    L = len(cells)
    tape = cells + [1] * Ns + [0] * 8
    p = L + Ns
    s = 2
    mx = p
    steps = 0
    while True:
        if p < 0:
            raise Escape()
        if p >= len(tape):
            tape.append(0)
        r = tape[p]
        if s == 5 and r == 0:
            raise Halt((steps, p - L, tape))
        tape[p] = TW[s][r]
        p += TM[s][r]
        s = TS[s][r]
        steps += 1
        if p > mx:
            mx = p
            if p < len(tape) and s == 2 and tape[p] == 0 and tape[p - 1] == 1:
                break
        if steps > maxsteps:
            raise RuntimeError("turn too long")
    newN = p - L
    assert all(tape[L:p]) and tape[L - 1] == 0, "block shape broken"
    return tape[:L], steps, newN


def turn(cells, ph):
    """One turn on a suffix (list of cells). Returns (newcells, newph, d, e)
    with 6*steps(N) = d*N + e for every N = ph mod 6 (N >= NS_BASE)."""
    n1 = ns_for(ph)
    c1, s1, N1 = raw_turn(list(cells), n1)
    c2, s2, N2 = raw_turn(list(cells), n1 + 6)
    assert c1 == c2 and N1 - n1 == 3 and N2 - n1 - 6 == 3, "turn depends on N"
    d = s2 - s1                       # steps per +6 of N
    e = 6 * s1 - d * n1
    return c1, (ph + 3) % 6, d, e


# ---- hash-consed suffixes: id 0 = empty; id -> (block, restid)
NODES = [None]
INTERN = {}


def cons(block, rest):
    key = (block, rest)
    i = INTERN.get(key)
    if i is None:
        i = len(NODES)
        NODES.append(key)
        INTERN[key] = i
    return i


def from_blocks(blocks):
    """blocks: list of ints 0..7, leftmost first. Suffix id built right to left
    so that id for k blocks = cons(blocks[-k], id for k-1 blocks)."""
    ids = [0]
    for b in reversed(blocks):
        ids.append(cons(b, ids[-1]))
    return ids[-1]


def to_blocks(sid):
    out = []
    while sid:
        b, sid = NODES[sid]
        out.append(b)
    return out


def blocks_to_cells(bl):
    c = []
    for b in bl:
        c += [(b >> 2) & 1, (b >> 1) & 1, b & 1]
    return c


def cells_to_blocks(c):
    return [(c[i] << 2) | (c[i + 1] << 1) | c[i + 2] for i in range(0, len(c), 3)]


ZERO = (0, 0, 0)  # (n turns, A, B)


def comp(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2] + y[1] * 3 * x[0])


MEMO = {}
TURNCACHE = {}
COUNT = {"concrete": 0, "calls": 0}


def concrete_turn(k, sid, ph):
    """Turn on the k-block suffix sid. Returns (newsid, newph, stat) or raises Escape."""
    key = (sid, ph)
    r = TURNCACHE.get(key)
    if r is not None:
        if r == "esc":
            raise Escape()
        return r
    COUNT["concrete"] += 1
    cells = blocks_to_cells(to_blocks(sid))
    try:
        nc, nph, d, e = turn(cells, ph)
    except Escape:
        TURNCACHE[key] = "esc"
        raise
    nsid = from_blocks(cells_to_blocks(nc))
    r = (nsid, nph, (1, d, e))
    TURNCACHE[key] = r
    return r


def length(sid):
    n = 0
    while sid:
        sid = NODES[sid][1]
        n += 1
    return n


def run(k, sid, ph):
    """Run turns on the k-block suffix until the next turn would read left of it.
    Returns (sid, ph, stat)."""
    key = (sid, ph)
    r = MEMO.get(key)
    if r is not None:
        return r
    COUNT["calls"] += 1
    stat = ZERO
    if k == 1:
        seen = set()
        while True:
            if (sid, ph) in seen:
                raise RuntimeError("cycle at k=1")
            seen.add((sid, ph))
            try:
                sid, ph, st = concrete_turn(1, sid, ph)
            except Escape:
                break
            stat = comp(stat, st)
    else:
        top, rest = NODES[sid]
        seen = set()
        while True:
            rest, ph, st = run(k - 1, rest, ph)
            stat = comp(stat, st)
            cur = cons(top, rest)
            if (cur, ph) in seen:
                raise RuntimeError("cycle at k=%d: non-halting loop" % k)
            seen.add((cur, ph))
            try:
                nsid, ph2, st = concrete_turn(k, cur, ph)
            except Escape:
                sid = cur
                break
            stat = comp(stat, st)
            ph = ph2
            top, rest = NODES[nsid]
        sid = cons(top, rest)
    r = (sid, ph, stat)
    MEMO[key] = r
    return r


def run_budget(k, sid, ph, budget):
    """Like run, but stop after at most `budget` turns. Returns (sid, ph, stat, done)
    where done=True means the next turn would escape the k-suffix."""
    r = MEMO.get((sid, ph))
    if r is not None and r[2][0] <= budget:
        return r[0], r[1], r[2], True
    stat = ZERO
    if k == 1:
        while stat[0] < budget:
            try:
                sid, ph, st = concrete_turn(1, sid, ph)
            except Escape:
                return sid, ph, stat, True
            stat = comp(stat, st)
        return sid, ph, stat, False
    top, rest = NODES[sid]
    while True:
        rest, ph, st, done = run_budget(k - 1, rest, ph, budget - stat[0])
        stat = comp(stat, st)
        cur = cons(top, rest)
        if not done:
            return cur, ph, stat, False
        if stat[0] >= budget:
            return cur, ph, stat, False
        try:
            nsid, ph, st = concrete_turn(k, cur, ph)
        except Escape:
            return cur, ph, stat, True
        stat = comp(stat, st)
        top, rest = NODES[nsid]


def load_dump(line, margin=20):
    f = line.split()
    d = dict(zip(f[0:-1:2], f[1::2]))
    turnno = int(d["turn"]); steps = int(d["steps"]); N = int(d["N"])
    cells = [int(ch) for ch in f[-1]]
    pad = (-len(cells)) % 3
    cells = [0] * (pad + 3 * margin) + cells
    return turnno, steps, N, cells_to_blocks(cells)
