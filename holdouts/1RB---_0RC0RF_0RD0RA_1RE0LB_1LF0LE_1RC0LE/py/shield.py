"""The shield left of cell 13: the 26 pairs of tails used by lean/Shield.lean.

usage: python3 py/shield.py [STEPS]        (default 2e7; prints the closure and the Lean list `pairs`)

Run this table from E (the partner, 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE mirrored) and from A.  Cut the first
run's tape at cell 13 and the second's at cell 20 (positions from the start cell).  Left of the cut the tape is
always (10)^m t: a block that grows by one pair at each visit to the left end, then a short tail t.  The script

1. collects (m mod 2, t) of both runs at every leftward crossing of the cut (the crossings pair up one to one);
2. closes the set of pairs under every visit from the right: the head enters on the tail's last cell in B, E or F
   (the states a left move can enter), runs on the tail, and a step onto the block in E is one move (`gadget` in
   lean/Shield.lean: back across the block's end 4m+3 steps later in A if m is even, F if odd, block one pair longer),
   any other state moves the block's last pair into the tail (a split);
3. checks that both visits of a pair return across the cut in the same state, with a pair of the set again, and
   with the block long enough (`need`: 2 pairs if the tail begins with 0, else 1);
4. checks that every crossing of the real runs up to STEPS lands in the set with the same entry state.

Nothing about the tape right of the cut is used: step 2 lets the head enter in any state at any time.
"""
import sys

M = '1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE'
T = [[None if g[3 * y:3 * y + 3] == '---' else
      (int(g[3 * y]), 1 if g[3 * y + 1] == 'R' else -1, 'ABCDEF'.index(g[3 * y + 2])) for y in (0, 1)]
     for g in M.split('_')]
XS, XL = 13, 20  # the cut in the run from E and in the run from A


def crossings(start, x, steps):
    """(m, tail, entry state) at every leftward crossing of cell x; tail left to right."""
    N = 1 << 24
    tape = bytearray(N); off = N // 2; h = 0; s = 'ABCDEF'.index(start); lo = 0; out = []
    for _ in range(steps):
        w, d, s2 = T[s][tape[h + off]]
        tape[h + off] = w; old = h; h += d; s = s2; lo = min(lo, h)
        if old == x and h == x - 1:
            L = tape[lo + off:x + off].lstrip(b'\x00')
            m = 0
            while L[2 * m:2 * m + 2] == b'\x01\x00':
                m += 1
            out.append((m, tuple(L[2 * m:]), s))
    return out


def asim(p, n, lw, rw, s, fuel=2000):
    """lean/Shield.lean's `asim`: p parity of m, n lower bound of m, lw nearest first, head on rw[0]."""
    lw, rw = list(lw), list(rw)
    while rw:
        if fuel == 0:
            return None
        fuel -= 1
        tr = T[s][rw[0]]
        if tr is None:
            return None
        w, d, s2 = tr
        if d == 1:
            lw, rw, s = [w] + lw, rw[1:], s2
        elif lw:
            lw, rw, s = lw[1:], [lw[0], w] + rw[1:], s2
        elif s2 == 4:
            if n < 1:
                return None
            s, p, n, rw = (5 if p else 0), 1 - p, n + 1, [w] + rw[1:]
        else:
            if n < 2:
                return None
            p, n, lw, rw, s = 1 - p, n - 1, [1], [0, w] + rw[1:], s2
    return p, n, lw, s


def need(e):
    return 2 if e[1][-1] == 0 else 1   # left stream: last entry is the tail's leftmost cell


def target(res_s, res_l, pairs):
    for e in pairs:
        ok = True
        js = []
        for (p, n, lw, _), t, pe in ((res_s, e[1], e[0]), (res_l, e[3], e[2])):
            j = (len(lw) - len(t)) // 2
            if len(lw) < len(t) or tuple(lw) != t + (0, 1) * j or (p + j) % 2 != pe or n + j < need(e):
                ok = False
                break
        if ok:
            return e
    return None


def main():
    steps = int(float(sys.argv[1])) if len(sys.argv) > 1 else int(2e7)
    cs, cl = crossings('E', XS, steps), crossings('A', XL, steps)
    n = min(len(cs), len(cl))
    # left streams (nearest cell first): reversed tails
    start = {(a[0] % 2, a[1][::-1], b[0] % 2, b[1][::-1]) for a, b in zip(cs[:200], cl[:200])}
    pairs = set(start)
    while True:
        new = set()
        for e in pairs:
            for q in (1, 4, 5):
                rs = asim(e[0], need(e), e[1][1:], e[1][:1], q)
                rl = asim(e[2], need(e), e[3][1:], e[3][:1], q)
                assert rs and rl and rs[3] == rl[3], ('visit fails', e, q)
                lw_s, lw_l = tuple(rs[2]), tuple(rl[2])
                if target(rs, rl, pairs) is None:
                    # canonical form: strip block pairs from the far end
                    def canon(r):
                        p, nn, lw, _ = r
                        lw = list(lw); j = 0
                        while lw[-2:] == [0, 1] and len(lw) > 2:
                            lw = lw[:-2]; j += 1
                        return (p + j) % 2, tuple(lw)
                    (ps, ts), (pl, tl) = canon(rs), canon(rl)
                    new.add((ps, ts, pl, tl))
        if not new - pairs:
            break
        pairs |= new
    pairs = sorted(pairs)
    for e in pairs:   # final check with the exact Lean condition
        for q in (1, 4, 5):
            rs = asim(e[0], need(e), e[1][1:], e[1][:1], q)
            rl = asim(e[2], need(e), e[3][1:], e[3][:1], q)
            assert rs[3] == rl[3] and target(rs, rl, pairs) is not None, ('not closed', e, q)
    ok = sum(1 for a, b in zip(cs[:n], cl[:n])
             if (a[0] % 2, a[1][::-1], b[0] % 2, b[1][::-1]) in set(pairs) and a[2] == b[2])
    print(f'{len(pairs)} pairs, closed; {ok} of {n} real crossings up to {steps} steps are in the set')
    for e in pairs:
        print(e[0], ''.join(map(str, e[1][::-1])), e[2], ''.join(map(str, e[3][::-1])))
    B = lambda v: '[' + ', '.join('true' if c else 'false' for c in v) + ']'
    print(',\n'.join(f"  ({'true' if e[0] else 'false'}, {B(e[1])}, {'true' if e[2] else 'false'}, {B(e[3])})"
                     for e in pairs))


if __name__ == '__main__':
    main()
