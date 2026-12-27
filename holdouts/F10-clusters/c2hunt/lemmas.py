"""The lemmas behind model.py, each proved for all block lengths by prover.py.  Run: python3 lemmas.py"""
import sys
from prover import *
G = {'|': '1', 'y': '001', 'x': '0001'}

def pieces(toks):
    out = []
    for t in toks:
        if not (isinstance(t, int) and t == 0): out.append(G[t] if isinstance(t, str) else ('01', t))
    return out

def cfg(kind, L=(), K=0, m=0, R=()):
    """The configuration of a model state.  L may start with 'WALL' and R may end with it."""
    L = list(L); R = list(R); lend = rend = 'blank'
    if L and L[0] == 'WALL': lend = 'wall'; L = L[1:]
    if R and R[-1] == 'WALL': rend = 'wall'; R = R[:-1]
    if kind == 'EV2': return Cfg([], 2, ['00', '1'] + pieces(R), 'blank', rend)
    left = ['1'] + pieces(L + [K])
    if kind == 'P':      # head in state D on the 1 that the | hangs on
        return _p(left, m, R, lend, rend)
    if kind == 'W':      # head in state E on the first 0 of the y
        return Cfg(left, 4, ['001', ('01', m), '0001'] + pieces(R), lend, rend)
    if kind == 'S':      # sweep: L K | | m R, head in state C on the 1 of the second |
        return Cfg(left + ['1'], 2, ['1', ('01', m)] + pieces(R), lend, rend)
    if kind == 'B':      # walk against the blank end: m x R, head in state E two cells left of the first 1
        return Cfg([], 4, ['00', '1', ('01', m), '0001'] + pieces(R), 'blank', rend)
    if kind == 'M':      # a walk has merged two blocks into the block m: L | m R, head in state A on the last 1 of L
        left = ['1'] + pieces(L + [K])
        return _h(left, 0, ['1', '1', ('01', m)] + pieces(R), lend, rend)
    raise ValueError(kind)

def prove(name, a, b, maxsteps=20000):
    try: n = reach(a, b, maxsteps); print('proved  %-34s %5d steps' % (name, n)); return True
    except Fail as e: print('FAILED  %-34s %s' % (name, e)); return False

def _h(left, q, right, lend, rend):
    # take the last 1 of the left part as the head cell: block k = (01)^k = 0 (10)^(k-1) 1
    last = left[-1]
    if isinstance(last, str): assert last.endswith('1'); left = left[:-1] + [last[:-1]]
    else: left = left[:-1] + [('01', last[1] - 1), '0']
    return Cfg(left, q, right, lend, rend)

def _p(left, m, R, lend, rend): return _h(left, 3, ['1', '1', ('01', m), '0001'] + pieces(R), lend, rend)
