"""Where the near misses of 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD come from (block rules of py/handsim.py).

The halt needs the head block to run out of ones exactly two cells into a block of zeros: it enters a block Z of zeros
with an even number r of ones and Z = r + 2.  This script

1. checks the exit formula of a block of copies: a block (01)^m planted with q = 1, r = 0 is used up by the tripling
   counter in stages r_k = 2*3^k - 2; with k the least k >= 1 such that m + k + 3 <= 3^(k+1) and m_k = m - 3^k + k + 1
   even, the head block leaves it with  q = 1 + 3 m_k / 2,  r = 3^(k+1) - (m + k + 3)  (the distance from m + k + 3 up
   to a power of 3; for m_k odd one copy is left, with one more 1);
2. lists, by the cycle where it first appears, every distinct entry (Z, r) into a block of zeros with r even and Z > r,
   and every zero-making spawn (q, r): the small ones form a fixed repertoire that recurs in every later cycle, and
   each new cycle adds entries with larger gaps Z - r.

3. (--screen) tests whether the near misses could be kept away from the halt by a modular or linear invariant: over the
   distinct entries into zeros (Z, r) with r even and Z >= r it lists which residues of Z - r mod M occur (the halt
   needs Z - r = 2, the other uncovered words Z - r = 1, 3, 4), the range of Z / m against the planted block (01)^m
   eaten just before, and the parity of r at zero-making spawns (r = 3 would halt).

usage: python3 nearmiss.py [CYCLES] [--screen [START]]   (default 22 cycles, a few seconds; START A, C or E)"""
import os
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import handsim  # noqa: E402


def exit_formula(m):
    k = 1
    while m + k + 3 > 3 ** (k + 1):
        k += 1
    mk = m - 3 ** k + k + 1
    return k, mk, 1 + 3 * mk // 2, 3 ** (k + 1) - (m + k + 3)


def check_formula(M=5000):
    handsim.SINGLE = True
    ok = tot = 0
    for m in range(1, M):
        k, mk, q0, r0 = exit_formula(m)
        if mk % 2:
            continue
        W, q, r = [('O',), ('Z', 10 ** 6), ('P', m)], 1, 0
        while W[-1][0] == 'P' and W[-1][1] >= 1:
            W, q, r, _, _ = handsim.step(W, q, r)
            W = handsim.norm(W)
        tot += 1
        ok += (q, r) == (q0, r0)
    handsim.SINGLE = False
    print(f"exit formula: {ok} of {tot} planted blocks (01)^m, m < {M}, m_k even, agree with the rules")


def levels(NC):
    w, q, r, c = [('O',), ('P', 3)], 1, 0, 0
    first, cnt = {}, defaultdict(int)
    while c < NC:
        w2, q2, r2, _, name = handsim.step(w, q, r)
        key = None
        if name == 'z_round' and w and w[-1][0] == 'Z' and r % 2 == 0 and w[-1][1] > r:
            key = ('zeros', w[-1][1], r)
        elif name in ('spawn_zp_odd', 'spawn_p_even', 'spawn_end_odd'):
            key = ('spawn', q, r)
        if key:
            first.setdefault(key, c)
            cnt[key] += 1
        w, q, r = handsim.norm(w2), q2, r2
        if not w and q == 1:
            c += 1
    print(f"entries into zeros with r even and Z > r, first {NC} cycles, by the cycle of first appearance:")
    by = defaultdict(list)
    for k, c0 in first.items():
        if k[0] == 'zeros':
            by[c0].append(k)
    for c0 in sorted(by):
        g = min(by[c0], key=lambda k: k[1] - k[2])
        print(f"  cycle {c0:2d}: {len(by[c0]):3d} new, smallest gap Z - r = {g[1] - g[2]} (Z = {g[1]}, r = {g[2]}, seen "
              f"{cnt[g]} times)")
    sp = sorted((k for k in first if k[0] == 'spawn'), key=lambda k: k[2])[:6]
    print("smallest r at a zero-making spawn:", ", ".join(f"r = {k[2]} (q = {k[1]}, from cycle {first[k]}, "
                                                          f"{cnt[k]} times)" for k in sp))


def screen(NC, start='A'):
    p0 = {'A': 3, 'C': 7, 'E': 5}[start]
    w, q, r, c = [('O',), ('P', p0)], 1, 0, 0
    ent, ratio, sp = set(), [], defaultdict(set)
    cur = None   # (Z, m) when the head starts on a block (01)^m that sits right after zeros Z
    while c < NC:
        if cur is None and len(w) >= 2 and w[-1][0] == 'P' and w[-2][0] == 'Z':
            cur = (w[-2][1], w[-1][1])
        w2, q2, r2, _, name = handsim.step(w, q, r)
        if name == 'z_round' and w and w[-1][0] == 'Z' and r % 2 == 0 and w[-1][1] >= r:
            ent.add((w[-1][1], r))
            if cur and cur[0] == w[-1][1]:
                ratio.append(cur[0] / cur[1])
        elif name in ('spawn_zp_odd', 'spawn_p_even', 'spawn_end_odd'):
            sp['left end' if name == 'spawn_end_odd' else 'inside'].add((q, r))
        w, q, r = handsim.norm(w2), q2, r2
        if cur and not (w and ((w[-1][0] == 'P' and len(w) >= 2 and w[-2][0] == 'Z') or w[-1] == ('Z', cur[0]))):
            cur = None
        if not w and q == 1:
            c += 1
    print(f"start {start}, {NC} cycles: {len(ent)} distinct entries into zeros with r even and Z >= r")
    for M in (2, 3, 4, 5, 7, 8, 9, 16, 27, 32, 64, 81):
        res = {(a - b) % M for a, b in ent}
        print(f"  Z - r mod {M:2d}: {len(res):2d} of {M} residues occur; the halting residue 2 % {M} "
              f"{'occurs' if 2 % M in res else 'is AVOIDED'}")
    if ratio:
        print(f"  Z / m (zeros against the planted block eaten just before): {min(ratio):.3g} to {max(ratio):.3g}")
    for k, v in sp.items():
        par = sorted({b % 2 for _, b in v})
        print(f"  zero-making spawns ({k}): {len(v)} distinct (q, r), parities of r: {par}, smallest r "
              f"{min(b for _, b in v)}")


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    if '--screen' in sys.argv:
        screen(int(args[0]) if args else 22, args[1] if len(args) > 1 else 'A')
    else:
        check_formula()
        levels(int(args[0]) if args else 22)
