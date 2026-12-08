"""The old charge is harmless for all time: the budget check behind lean/OldCharge49669.lean.

At the start of round 49,669 the counter is (n0; X :: S0) with the charged block X first (the pair made in the A
phase of round 49,668).  The groups S0 right of X evolve on their own (`sstep`: one bounce of S0 per arrival of a
borrow at X), and X loses at most one per arrival (lean/Frame.lean).  So if S0 becomes a free tail after B arrivals
with B < |X|, the pair never causes a halt (lean/OldCharge.lean).  This script

  - computes the state of round 49,669 with skip.py (trusted, from blank tape),
  - follows S0 with the checker of lean/Budget.lean (`move`: a K-round skip, else a counter jump, else one bounce;
    the same checks, in the same order), counting the arrivals B0 until S0 is a free tail,
  - writes lean/Data49669.lean (N0, DX0, X0, S0, B0) and lean/Ckpt49669.lean (the state after every SEG moves, for
    the kernel to check segment by segment in lean/Seg49669_*.lean).

    python3 py/budget.py            # check B0 < X0 and print the move counts
    python3 py/budget.py write      # also (re)write the two Lean data files

A run takes a few seconds.
"""
import os
import sys

sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from model import START, bounce_lean
from charge import tail_free, charges
from skip import Sim, first_normal

ROUND = 49669
SEG = 100


# ---- the checker of lean/Budget.lean ----

def freeS(S):
    return tail_free([(0, 1)] + S)


def sstep(S):
    r = bounce_lean(0, S)
    if r[0] != 'next':
        return None
    return r[2][1:] if r[1] == 0 else r[2]


def value(G):
    v = 0
    for d, _ in reversed(G):
        v = d + 3 * v
    return v


def jl(V, D, ns):
    """the groups after D decrements of the counter with value V (Budget.jl)"""
    out = []
    for n in ns:
        c = V // 3 - (V - D) // 3
        out.append(((V - D) % 3, max(0, n - c)))
        V, D = V // 3, c
    return out


def hon(V, D, ns):
    for n in ns:
        c = V // 3 - (V - D) // 3
        if c > n:
            return False
        V, D = V // 3, c
    return True


def no_zero(G):
    return all(g != (0, 0) for g in G)


def jd(H):
    """Budget.jd: None (no bound) or the most decrements before a group would empty"""
    best = None
    Lp, p = 0, 1
    for d, n in H:
        L1 = Lp + d * p
        q = 3 * p
        if n >= 1:
            ev = L1 + 1 + (n - 1) * q
        else:
            ev = L1 + 1
            if d >= 1:
                ev = min(ev, Lp + 1 + (d - 1) * p)
        best = ev - 1 if best is None else min(best, ev - 1)
        Lp, p = L1, q
    return best


def try_jump(S):
    k = 0
    while k < len(S) and S[len(S) - 1 - k] == (0, 0):
        k += 1
    T = [(0, 0)] * k
    H = S[:len(S) - k]
    ns = [n for _, n in H]
    m = len(H)
    V = value(H)
    b = jd(H)
    if k == 2:
        D = b if b is not None else 0
        V = V + (D + 1) * 3 ** m
    else:
        D = V if b is None else min(V, b)
    if not (0 < D and jl(V, 0, ns) + T == S and D <= V and hon(V, D, ns) and no_zero(jl(V, D, ns))
            and (k == 2 or V < 3 ** m)):
        return 0, S
    return D, jl(V, D, ns) + T


def rates(m):
    return [3 ** (m - 1 - i) if i < m - 1 else 2 for i in range(m)]


def try_round(S):
    cs = [n for _, n in S]
    if not S or any(d != 2 for d, _ in S):
        return 0, S
    K = min(c // r for c, r in zip(cs, rates(len(cs))))
    if K >= 1 and all(K * r <= c for c, r in zip(cs, rates(len(cs)))):
        return K * (3 ** len(cs) + 1), [(2, max(0, c - K * r)) for c, r in zip(cs, rates(len(cs)))]
    return 0, S


def move(B, S, stats=None):
    """Budget.move"""
    for kind, f in (('round', try_round), ('jump', try_jump)):
        D, S2 = f(S)
        if 0 < D <= B:
            if stats is not None:
                stats[kind] += 1
            return B - D, S2
    S2 = sstep(S)
    if S2 is None or B < 1:
        return None
    if stats is not None:
        stats['single'] += 1
    return B - 1, S2


def count(S):
    """the arrivals the checker's path uses until S is a free tail"""
    N = 0
    while not freeS(S):
        r = move(10 ** 400, S)
        assert r is not None, 'S halts on its own'
        N += 10 ** 400 - r[0]
        S = r[1]
    return N


# ---- the state of round 49,669 and the Lean data ----

def state():
    r0, n0, G = first_normal(START[0], START[1], 0)
    s = Sim(n0, G, r0)
    while s.rounds < ROUND:
        s.step()
    return s.state()


def data_lean(n0, X, S, B):
    groups = ',\n'.join('  (%d, %d)' % g for g in S)
    return f'''import Budget

/-! # The charge of round 49,669 (data)

At the start of round 49,669 the counter is `(n0; X :: S0)`: {len(S) + 1} groups, the first of them the block `X` that
carries the charge made in the A phase of round 49,668, the {len(S)} groups `S0` right of it.  The state comes from
`py/skip.py` (trusted: the round-skipping run from blank tape, checked against the exact model).  `X0` is the
length of `X`; `B0` is the number of arrivals at `S0` before `S0` is a free tail (`py/budget.py`).
-/

namespace H40361

/-- The front block at round 49,669. -/
def N0 : Nat := {n0}

/-- The digit of the charged block at round 49,669. -/
def DX0 : Nat := {X[0]}

/-- The length of the charged block at round 49,669 ({len(str(X[1]))} digits). -/
def X0 : Nat := {X[1]}

/-- The {len(S)} groups right of the charged block at round 49,669. -/
def S0 : List (Nat × Nat) := [
{groups}]

/-- The arrivals at `S0` until it is a free tail ({len(str(B))} digits; `X0 / B0` is about {X[1] / B:.4f}). -/
def B0 : Nat := {B}

end H40361
'''


def ckpt_lean(cps):
    out = ['import Data49669', '',
           '/-! # Checkpoints on the orbit of `S0` (data, from `py/budget.py`)', '',
           f'`CB i`, `CS i`: the budget and the groups after `{SEG} * i` checker moves from `(B0, S0)`. -/', '',
           'namespace H40361', '']
    for i, (b, s) in enumerate(cps[1:], 1):
        out.append(f'def CB{i} : Nat := {b}')
        out.append(f'def CS{i} : List (Nat × Nat) := [' + ', '.join('(%d, %d)' % g for g in s) + ']')
        out.append('')
    out.append('end H40361')
    return '\n'.join(out) + '\n'


def main():
    n0, G = state()
    ch = charges(G)
    assert ch and ch[0][0] == 0, ch
    X, S = G[0], G[1:]
    B = count(S)
    print(f'round {ROUND}: {len(G)} groups, n0 = {n0}, X = ({X[0]}, {len(str(X[1]))} digits)')
    print(f'B0 = {len(str(B))} digits, X0 / B0 = {X[1] / B:.4f}, B0 < X0: {B < X[1]}')
    stats = {'round': 0, 'jump': 0, 'single': 0}
    cps = [(B, S)]
    b, s = B, S
    while not freeS(s):
        for _ in range(SEG):
            if freeS(s):
                break
            b, s = move(b, s, stats)
        cps.append((b, s))
    print(f'moves {stats}, {len(cps) - 1} segments of {SEG}, end ({b}, {s})')
    assert B < X[1] and freeS(s)
    if sys.argv[1:] == ['write']:
        L = os.path.join(HERE, '..', 'lean')
        open(os.path.join(L, 'Data49669.lean'), 'w').write(data_lean(n0, X, S, B))
        open(os.path.join(L, 'Ckpt49669.lean'), 'w').write(ckpt_lean(cps))
        print('wrote lean/Data49669.lean, lean/Ckpt49669.lean')


if __name__ == '__main__':
    main()
