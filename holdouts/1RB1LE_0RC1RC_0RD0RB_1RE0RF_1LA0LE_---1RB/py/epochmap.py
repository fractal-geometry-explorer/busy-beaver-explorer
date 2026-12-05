"""1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB: the epoch map, A' = 3A + 2 - d.

A top countdown starts at the blank right end as `0 0 0 1 (10)^A 1 E>` and ends, A rounds later, as
`P 0 1^(2A+2) 0 0 1 0 0 (10)^(3A) 1 E>` with P its parent.  The erase sweep turns this into a gap of 2A + 2 zeros and
a block of 6A + 1 ones; the parent's subtree runs its countdowns in the gap (6 zeros a round), then in the block
(2 ones a round), and the next top countdown is born from what is left of the block.

usage:
  python3 epochmap.py replay           the refill inside the gap is the same run every time: refills after visits
                                       106, 259, 712 (first 60 cells of the gap) and 712, 5638 (first 450 cells)
                                       compared at every right turn of the head (direct simulation, ~30 s)
  python3 epochmap.py deficit LO HI    for the standard parent `0 1 1 0 0 1 (10)^c 0` (c = 10^6): the next A and
                                       d = 3A + 2 - A' for A = LO .. HI-1 (accelerated simulator, exact)
  python3 epochmap.py windows HI       the same, summarised: where d > 0 and the special values of A
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import msim
from msim import Sim, Config, Blank, totoks, jump, norm, show_items

M = "1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB"


# ---------------------------------------------------------------- the refill replays one fixed run
def _table():
    T = {}
    for s in range(6):
        for b in range(2):
            t = M[s * 7 + b * 3:s * 7 + b * 3 + 3]
            if t[0] != '-':
                T[(s, b)] = (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return T


def refill_turns(entry_visit, W, maxsteps=3 * 10**6):
    """Direct simulation to the visit `entry_visit` of the right end, then to the moment the head enters the gap
    (state D on a run of 0s); returns the gap length and, at every right turn of the head inside or right of the
    gap, (head offset, state, the first W cells of the gap region)."""
    T = _table(); N = 1 << 22
    tape = bytearray(N); p = N // 4; hi = p; s = 0; vis = 0
    while vis < entry_visit:
        w, d, s = T[(s, tape[p])]; tape[p] = w; p += d
        if p > hi:
            hi = p
            if s == 4: vis += 1
    while not (s == 3 and not any(tape[p:p + 40])):
        w, d, s = T[(s, tape[p])]; tape[p] = w; p += d
    x0 = p; g = 0
    while tape[x0 + g] == 0: g += 1
    out = []; lastd = 0
    for _ in range(maxsteps):
        p0 = p
        w, d, s = T[(s, tape[p])]; tape[p] = w; p += d
        if lastd > 0 and d < 0 and p >= x0:
            out.append((p - x0, s, bytes(tape[x0:x0 + W]).rstrip(b'\x00')))
        lastd = d
    return g, out


def replay():
    for W, vs in ((60, (106, 259, 712)), (450, (712, 5638))):
        res = [refill_turns(v, W) for v in vs]
        a = res[0][1]
        for v, (g, b) in zip(vs[1:], res[1:]):
            k = 0
            while k < min(len(a), len(b)) and a[k] == b[k]:
                k += 1
            far = max(x[0] for x in a[:k])
            print("refills after visits %d (gap %d) and %d (gap %d): the first %d cells of the gap agree at the first %d "
                  "right turns, until the head reaches cell %d" % (vs[0], res[0][0], v, g, W, k, far))


# ---------------------------------------------------------------- the deficit for the standard parent
def next_A(A, parent=('1011001', ('10', 10**6), '0'), maxmoves=2_000_000):
    """From the end of a top countdown of A rounds with the given parent, the A of the next top countdown."""
    s = Sim()
    li = list(parent) + [('11', A + 1), '00100', ('10', 3 * A), '1']
    s.c = Config([Blank()] + totoks(li), 4, [Blank()])
    found = []
    orig = msim.match_unit_tail
    def spy(l, t1):
        m = orig(l, t1)
        if m and t1 and m[2] == 0 and s.visits > 0:
            found.append(m[1])
        return m
    msim.match_unit_tail = spy
    try:
        while not found and s.moves < maxmoves:
            c = s.c; r = c.right
            if (c.state == 4 and (r == [Blank()] or (len(r) > 2 and r[0] == 1 and r[1] == 0))) or \
               (c.state == 0 and len(r) > 2 and r[0] == 1 and r[1] == 1):
                if jump(s):
                    continue
            if s.move() == 'visit':
                norm(s.c)
    finally:
        msim.match_unit_tail = orig
    return found[0] if found else None


def windows(hi):
    rows = [(A, next_A(A)) for A in range(1, hi)]
    spec = [A for A, A2 in rows if A2 == 2]
    win, cur = [], None
    for A, A2 in rows:
        if A2 in (None, 2) or 3 * A + 2 - A2 == 0:
            continue
        d = 3 * A + 2 - A2
        if cur and A - cur[1] == 3 and d == cur[3] - 1:
            cur[1], cur[3] = A, d
        else:
            if cur: win.append(cur)
            cur = [A, A, d, d]
    if cur: win.append(cur)
    for w in win:
        print("A = %d, %d, ..., %d (A mod 3 = %d): d = %d down to %d; every other A in this range: d = 0"
              % (w[0], w[0] + 3, w[1], w[0] % 3, w[2], w[3]))
    print("special A (the cut falls on a death; the next top countdown is a short one, A = 2):", spec)


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'replay':
        replay()
    elif cmd == 'deficit':
        for A in range(int(sys.argv[2]), int(sys.argv[3])):
            A2 = next_A(A)
            print(A, A2, None if A2 is None else 3 * A + 2 - A2)
    elif cmd == 'windows':
        windows(int(sys.argv[2]))
