"""Which Lean theorem covers each transfer start of block_sim's run, in 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---.

At each start `... c pairs, Q (0), n0 pairs, M[f, h, ..]` the tape left of Q is read cell by cell (runs of pairs
kept as counts) and matched against the left tapes and side conditions of the copy, drain, nesting, un-nesting,
fuel = gap + 1 and boundary theorems (lean/Copy, Drain, Nest, Unnest, FuelGap, Boundary). Prints the count per
theorem and every start that none covers (none, to 1.3e6 bounces).

usage: python3 py/cover.py 1.3e6      (from the machine's folder or py/; about 15 minutes)
"""
import sys, os, collections, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import block_sim as B

def left_stream(Y, need=40):
    """tokens nearest-first of the tape left of Q: ('P', n) runs of [1,0] pairs, or bits; stops after `need` bits"""
    out = []; nb = 0
    for t in reversed(Y):
        if t == 'B': out.append('END'); break
        if type(t) is int: out.append(('P', t))
        elif B.isM(t):
            for g in B.qit(t[1]):
                out.append(('P', g)); out += [0, 1, 1, 0, 0]; nb += 5
                if nb > need: break
        else: out.append(int(t)); nb += 1
        if nb > need: break
    norm = []
    for x in out:
        if isinstance(x, tuple) and x[0] == 'P':
            if x[1] == 0: continue
            if x[1] <= 4: norm += [1, 0] * x[1]; continue
            if norm and isinstance(norm[-1], tuple) and norm[-1][0] == 'P': norm[-1] = ('P', norm[-1][1] + x[1]); continue
        norm.append(x)
    return norm

def pairs_at(S, k):
    n = 0
    while k < len(S):
        x = S[k]
        if isinstance(x, tuple) and x[0] == 'P': n += x[1]; k += 1
        elif x == 1 and k + 1 < len(S) and S[k + 1] == 0: n += 1; k += 2
        else: break
    return n, k

W0 = [0, 1, 1, 0, 0]
def starts_w0(S, k=0):
    return S[k:k + 5] == W0
def run_after(S, k):
    return pairs_at(S, k)[0]

def movers_bot(S, k):
    """S[k:] is `movers os Bot` with every gap >= 1: (pairs, 0 1 1 0 0)* then 1 and the left end"""
    while True:
        if S[k:k + 2] == [1, 'END']: return True
        m, k = pairs_at(S, k)
        if m < 1 or not starts_w0(S, k): return False
        k += 5

MV1 = [1, 0, 0, 1, 1, 0, 0]
def cover(c, n0, gs, L, full=None):
    f = gs[0]; rl = len(gs); h = gs[1] if rl > 1 else None; out = []
    if c == 0 and f >= 3 and L == [1, 'END']: out.append('bot_start')
    if c == 0 and f >= 2 and L[:12] == [1, 1, 1, 0, 0] + MV1 and full is not None:
        F = full(); k = F.index(1)
        if F[k:k + 12] == [1, 1, 1, 0, 0] + MV1 and movers_bot(F, k + 12): out.append('merge_res')
    w0 = starts_w0(L); x1 = run_after(L, 5) if w0 else 0
    if w0 and x1 >= 1:
        if c % 2 == 0 and f >= c + 3: out.append('copy_even')
        if c % 2 == 1 and f >= c + 4: out.append('copy_odd')
    if w0 and rl == 1:
        if f % 2 == 0 and f >= 2 and c >= f + 3: out.append('drain/merge_even')
        if f % 2 == 1 and f >= 3 and c >= f + 2: out.append('drain/merge_odd')
    if rl >= 3 and 1 <= f < c and h >= 2: out.append('nest')
    if rl == 2 and 1 <= f < c and h >= 2: out.append('nest2')
    if f == 0 and rl >= 2 and h >= 2 and (c >= 1 or w0): out.append('nest_zero')
    if n0 == 4 and c % 2 == 1 and f == c + 1:
        if rl >= 3 and h >= 2: out.append('fuel_gap')
        if rl == 1 and w0 and x1 >= 2: out.append('fuel_gap_solo')
    if c % 2 == 1 and f == c + 3 and rl >= 2 and h >= 2 and w0 and x1 >= 1: out.append('copy_odd_f3')
    # lean/Cases.lean: nesting heads for fuel level with the gap or one or two pairs past it (then any tail)
    if rl >= 2 and h >= 2 and w0:
        if c % 2 == 0 and c >= 2 and f == c: out.append('eq_even_head')
        if c % 2 == 0 and c >= 2 and f == c + 1: out.append('p1_even_head')
        if c == 0 and f == 1: out.append('p1_zero_head')
        if c % 2 == 1 and f == c: out.append('eq_odd_head' if c >= 3 else 'eq_one_head')
        if c % 2 == 1 and f == c + 1: out.append('fuel_gap_head_any')
        if c % 2 == 1 and f == c + 2 and x1 >= 1: out.append('p2_odd_head')
    if c % 2 == 0 and f == c + 2 and rl >= 2 and h >= 2 and w0 and x1 >= 1: out.append('copy_even_f2')
    if c % 2 == 0 and f >= c + 3 and w0 and x1 == 0 and len(L) > 5 and L[5] == 1: out.append('copy_even_bit')
    if c == 0 and f >= 2 and L[:7] == [1, 1, 0, 0, 1, 1, 0]: out.append('unnest_res1')
    if c % 2 == 1 and f >= c + 2 and L[:11] == [1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0]: out.append('frozen_1100')
    # frozen starts: L = bit then run then w0
    if L and L[0] in (0, 1) and f >= c + 2:
        b = L[0]; m, k2 = pairs_at(L, 1)
        rest_w0 = starts_w0(L, k2)
        if rest_w0:
            if c % 2 == 0 and b == 1 and m >= 2: out.append('unnest_own1')
            if c % 2 == 0 and b == 0 and m >= 1 and f >= c + 3: out.append('unnest_own0')
            if c % 2 == 1 and b == 1: out.append('unnest_join1')
            if c % 2 == 1 and b == 0: out.append('unnest_join0')
    return out

def main(nb):
    ms, Y, steps = B._exact_start()
    i = 0; res = collections.Counter(); unc = []
    while i < nb:
        ds, db = B.run_bounces(Y); B.normalize(Y); i += db
        if not (len(Y) >= 4 and B.isM(Y[-1]) and Y[-1][1].exact() and Y[-3] in ('0', '1') and type(Y[-2]) is int
                and 2 <= Y[-2] <= 4):
            continue
        if Y[-3] != '0': res['Q long (not a start)'] += 1; continue
        n0 = Y[-2]; size = B.qsize(Y[-1][1])
        gs = list(itertools.islice(B.qit(Y[-1][1]), 3))
        S = left_stream(Y[:-3])
        c, k0 = pairs_at(S, 0)
        L = S[k0:]
        cv = cover(c, n0, gs, L, lambda: left_stream(Y[:-3], need=10 ** 9))
        if cv: res[cv[0]] += 1
        else: res['NOT COVERED'] += 1; unc.append((i, n0, c, gs, size, L[:10]))
    print(dict(res))
    for u in unc: print('not covered at bounce', *u)


if __name__ == '__main__':
    main(int(float(sys.argv[1])))
