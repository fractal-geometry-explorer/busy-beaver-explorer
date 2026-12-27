"""Unit table: collisions of the travelling head with one cluster of walls, and the prefix system built from it."""
import sys, functools
M = "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB"
T = {}
for i, g in enumerate(M.split('_')):
    for r in range(2):
        t = g[3 * r:3 * r + 3]
        T[(i, r)] = None if t[2] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
A, B, C, D, E_, F = range(6)
RPH = [(A, 1), (A, 0), (B, 1), (D, 0)]          # rightward travel, phase index = position in this cycle
RSET = {p: i for i, p in enumerate(RPH)}
LSET = {(C, 1), (B, 0)}
CTX = 80; DEX = 2
class Halt(Exception): pass

@functools.lru_cache(maxsize=None)
def collide(cl, lctx, rctx, side, ph):
    """cl: cluster string. lctx/rctx: 'bg' or 'blank'. side: 'L' (head arrives from the left, phase index ph) or 'R'.
    Returns (pieces, dlo, dhi, exit side, exit phase, steps) where pieces = [cluster, gap, cluster, ...]."""
    n = len(cl); c = [int(x) for x in cl]
    tape = [0] * (2 * CTX + n); lo = CTX; hi = CTX + n - 1
    tape[lo:hi + 1] = c
    if lctx == 'bg':
        for x in range(lo - 1, -1, -1): tape[x] = 1 - tape[x + 1]
    if rctx == 'bg':
        for x in range(hi + 1, len(tape)): tape[x] = 1 - tape[x - 1]
    if side == 'L':
        assert lctx == 'bg'; p = lo - 1; s, rd = RPH[ph]; assert tape[p] == rd, (cl, ph)
        for x in range(0, p): tape[x] ^= 1          # already swept by this pass
    else:
        assert rctx == 'bg'; p = hi + 1; s = C if tape[p] == 1 else B
        for x in range(p + 1, len(tape)): tape[x] ^= 1
    steps = 0
    def view_ext(exside, p):
        v = tape[:]
        if exside == 'R':
            for x in range(p, len(v)): v[x] ^= 1
        else:
            for x in range(0, p + 1): v[x] ^= 1
        a = 0; b = len(v) - 1
        if lctx == 'blank':
            while a < len(v) and v[a] == 0: a += 1
        if rctx == 'blank':
            while b >= 0 and v[b] == 0: b -= 1
        walls = [x for x in range(a, b) if v[x] == v[x + 1]]
        if lctx == 'blank': walls = [a - 1] + walls if a <= b else walls   # the edge counts as a wall just left of the first 1
        if rctx == 'blank': walls = walls + [b] if a <= b else walls
        return v, walls, a, b
    while True:
        rd = tape[p]
        if (s, rd) in RSET and rctx == 'bg':
            v, walls, a, b = view_ext('R', p)
            if not walls or p >= walls[-1] + 1 + DEX:
                ex = ('R', (RSET[(s, rd)] - (p - (walls[-1] + 2))) % 4 if walls else RSET[(s, rd)], p); break
        if (s, rd) in LSET and lctx == 'bg':
            v, walls, a, b = view_ext('L', p)
            if not walls or p <= walls[0] - DEX:
                ex = ('L', None, p); break
        t = T[(s, rd)]
        if t is None: raise Halt(cl)
        tape[p] = t[0]; p += t[1]; s = t[2]; steps += 1
        if p < 4 or p > len(tape) - 5: raise RuntimeError("context too small " + cl)
        if steps > 200000: raise RuntimeError("no exit " + cl)
    exside, exph, pex = ex
    if not walls: return ((), None, None, exside, exph, steps, pex - CTX)
    # extent in the view: from first wall cell to last wall cell (+1)
    L0 = walls[0] + (1 if lctx == 'blank' else 0); H0 = walls[-1] + (0 if rctx == 'blank' else 1)
    if lctx == 'blank': L0 = a
    if rctx == 'blank': H0 = b
    s2 = ''.join(str(x) for x in v[L0:H0 + 1])
    return ((s2,), L0 - CTX, H0 - (CTX + n - 1), exside, exph, steps, pex - CTX)
