"""How much reservoir is left when a marker meets a frozen marker (README, "How a halt happens").

Snapshots: t = 110, D = 0 t^2 1 0 1 0, head in E right of the tape.  A merge with a frozen marker 1 shows the wall 1 1.
 1. law: a marker is born next to a run z', crosses the runs y_1, ..., y_m (m >= 1), and dies in the run Y as t^a 1 t^b.
    The next one is born next to z = 5 y_1 - 14 and shows 1 1 at that wall with exactly 5 (z - 3 z') - 41 t left.
 2. window: a birth leaves the wall 1 1 standing exactly if the merge would show it at reservoir -2.
 3. an older wall further left has no such law: one run length moves the reservoir there by 1/2 per t, so it can be
    tuned to a freeze at any size.
Usage: python3 merge_law.py [SEED]      (about 30 s; every round is run, no jumps)
"""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rle import Sim
from levelsim import to_stack

D = ['0', 2, '1', '0', '1', '0']

def flat(L):
    """stack -> [gap, run, gap, ...]; every 110 belongs to a run"""
    out = ['']
    for w, n in L:
        if w == '110':
            if out[-1] == '' and len(out) > 1: out[-2] += n
            else: out += [n, '']
            continue
        for ch in w * n:
            out[-1] += ch
            if out[-1].endswith('110'):
                g = out[-1][:-3]
                if g == '' and len(out) > 1: out[-2] += 1; out[-1] = ''
                else: out[-1] = g; out += [1, '']
    return out

def reservoir(f):
    """e if the tape ends in D t^e, else None"""
    if len(f) > 4 and f[-3:-1] and f[-1] == '' and f[-3] == '1010' and f[-5] == '0' and f[-4] == 2: return f[-2]
    if f[-1] == '1010' and len(f) > 2 and f[-3] == '0' and f[-2] == 2: return 0
    return None

def rounds(tk, n):
    S = Sim(); S.L = to_stack(tk); S.R = []; S.q = 4; S.d = 1
    for r in range(1, n + 1):
        while True:
            if S.step() == 'H': return
            if not S.R and S.d == 1 and S.q == 4: break
        yield r, flat(S.L)

def blocks(first, runs):
    tk = list(first)
    for a in runs: tk += D + ([a] if a else [])
    return tk

def first_merge(tk, n):
    """(round, reservoir, births before it) at the first wall 1 1"""
    births = 1; low = False
    for r, f in rounds(tk, n):
        e = reservoir(f)
        if e == 0 and not low: births += 1
        low = e == 0
        if '11' in f[2:-1:2]: return r, e, births
    return None

def main():
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    ok = other = 0
    for _ in range(250):
        lo = random.choice([13, 20, 40]); m = random.randint(1, 3)
        zp = random.randint(lo, 3 * lo); ys = [random.randint(lo, 2 * lo) for _ in range(m)]
        crossed = 0; k = 0                       # runs the first marker crosses with its 3 z' + 1
        for y in ys:
            if crossed + 2 * y + 10 > 3 * zp: break
            crossed += 2 * y; k += 1
        if k == 0 or 5 * (5 * ys[0] - 14 - 3 * zp) - 41 < 0: continue
        got = first_merge(blocks([10], [8 * lo] + ys[::-1] + [zp, 0]), 60 * lo + 400)
        want = 5 * (5 * ys[0] - 14 - 3 * zp) - 41
        if got and got[2] == 2: assert got[1] == want, (ys, zp, got, want); ok += 1
        else: other += 1                         # the first marker died in its other phase, or at a crossing
    print('law: %d first merges, all with reservoir 5(z-3z\')-41; %d tapes without one in the second life' % (ok, other))
    left = [10] + D + [13]
    for gap in (2, 3, 4):
        tk = left + D + [30, '1', gap, '0', 40]
        shown = [r for r, f in rounds(blocks(tk, [60, 30]), 12) if '11' in f[2:-1:2]][0]
        froz = [e for e in range(0, 14) if '11' in list(rounds(blocks(tk, [60, e]), shown + 8))[-1][1][2:-1:2]]
        assert froz == [shown - 2]
    print('window: the wall 1 1 stays exactly if its merge would show it at reservoir -2')
    for s, Y, n, stays in ((101, 1033, 7000, False), (101, 1035, 7000, True), (101, 1037, 7000, False), (1001, 12285, 31000, True)):
        tk = blocks([10], [13]) + D + [5 * s, '1', 2 * s] + blocks([], [Y, s, s, 0]); run = 0
        for r, f in rounds(tk, n): run = run + 1 if '11' in f[2:-1:2] else 0
        assert (run > 0) == stays
        if run: print('older wall, s = %d, Y = %d: 1 1 frozen from round %d on' % (s, Y, n - run + 1))

if __name__ == '__main__': main()
