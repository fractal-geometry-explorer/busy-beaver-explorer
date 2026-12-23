"""Arithmetic model of the block list of 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---.

The tape is a list of tokens: an integer k is a run of k units `10`, and `|`, `y`, `x` are the gaps 0, 2, 3
between two 1s.  A state is one of
  ('EV2', toks)        the head in state C two cells left of the first 1, about to sweep right
  ('P', L, K, m, R)    pinch:  L K | m x R, the head in state D on the 1 that starts the |
  ('W', L, K, a, R)    walk:   L K y a x R, the head in state E on the first 0 of the y
  ('HALT',)
and step() does one rule: a sweep, or all the bounces of one pinch or walk in closed form.  The only tests are
"is this token a block or which marker" and the parity of m; the only arithmetic is adding and halving.
A situation without a rule raises Unknown; none is met from a single tape with 5 to 3,000,000 ones.

    python3 model.py N [STEPS]      print the states from the single tape with N ones
    f(n)                            ones of the next single tape (None if the machine halts first)

Checks: model_check.py (f(n) against the accelerator, random lists against lists.py) and model_micro.py
(every rule against the machine itself, step by step).
"""
class Unknown(Exception): pass

def addfirst(R, n):
    """Add n units to the block that starts R (a new block if R starts with a marker)."""
    if n == 0: return list(R)
    if R and isinstance(R[0], int): return [R[0] + n] + list(R[1:])
    return [n] + list(R)

def leftturn(L, blk, rest):
    """The head runs left through a block of blk units and meets the end of L."""
    if not L:
        # walk against the blank end: (blk-1) x rest, the x moves left one unit per bounce
        R = addfirst(rest, blk - 1)
        if not (R and isinstance(R[0], int)): R = [0] + R            # the first block is used up
        return ('EV2', [R[0] + 2] + R[1:])
    m = L[-1]; L2 = L[:-1]
    if L2 and isinstance(L2[-1], int): Q = L2[-1]; L2 = L2[:-1]
    else: Q = 0
    if m == '|': return ('P', L2, Q, blk - 1, rest)
    if m == 'y': return ('W', L2, Q, blk - 1, rest)
    raise Unknown('leftturn at', m)

def sweep(L, rest):
    """The head sweeps right over rest (already in the swept frame), L is behind it."""
    toks = list(rest)
    if 0 in toks: raise Unknown('sweep over an empty block', L, rest)
    for i, t in enumerate(toks):
        if t == '|' and i >= 1 and toks[i-1] == '|': return ('HALT',)      # the sweep runs into | |
        if t == 'y':
            if not (i >= 1 and isinstance(toks[i-1], int)): raise Unknown('sweep y', L, rest)
            return leftturn(L + toks[:i-1], toks[i-1], ['|'] + toks[i+1:])
        if t == 'x':
            # the sweep meets an x after the block J: one bounce of the pinch or walk that this x is in
            if not (i >= 1 and isinstance(toks[i-1], int)): raise Unknown('sweep x no block', L, rest)
            st = leftturn(L + toks[:i-1], toks[i-1], addfirst(toks[i+1:], 1))
            if st[0] not in ('P', 'W'): raise Unknown('sweep x at blank end', L, rest)
            return st
    full = L + toks
    if full[-1] == '|' and len(full) >= 2 and isinstance(full[-2], int):
        return ('W', full[:-2], full[-2] - 1, 0, [])     # a lone 1 at the right end
    if not isinstance(full[-1], int): raise Unknown('sweep end marker', full)
    return leftturn(full[:-1], full[-1], [])

def step(s):
    k = s[0]
    if k == 'HALT': return s
    if k == 'EV2':
        t = s[1]
        if not isinstance(t[0], int): raise Unknown('EV2 marker first', t)
        return sweep(['|'], [t[0] + 1] + t[1:])
    if k == 'P':
        _, L, K, m, R = s
        if m < 0: raise Unknown('P negative', s)
        if K == 0 and L and L[-1] == '|':
            # Q | | m x R: the two | fuse into a y and the head leaves through Q
            if len(L) >= 2 and isinstance(L[-2], int) and m >= 1:
                return after_merge(L[:-2], L[-2], ['y', m - 1, 'x'] + R)
            if [t for t in L if t != 0] == ['|'] and m >= 1: return ('HALT',)       # | | at the blank end
            raise Unknown('pinch under | |', s)
        n = m // 2
        if n: K += n; m -= 2 * n; R = addfirst(R, n)
        if m == 1:
            R2 = addfirst(R, 2)
            return sweep(L + [K, 'y'], R2)
        return leftturn(L, K + 1, ['|'] + R)
    if k == 'W':
        _, L, K, a, R = s
        if a < 0: raise Unknown('W negative', s)
        R = addfirst(R, a)
        if R and isinstance(R[0], int): r1 = R[0]; rest = R[1:]
        else: r1 = 0; rest = R
        Md = K + r1 + 3
        return after_merge(L, Md, rest)

def after_merge(L, B, rest):
    """A walk has merged two blocks into the block B; the head leaves it to the left."""
    L = [t for t in L if t != 0]
    if not L: return ('EV2', [B] + rest)
    if L == ['|']: return ('EV2', [B + 1] + rest)
    if L == ['|', '|']:
        if rest: raise Unknown('merge under leading | | with more on the right', L, B, rest)
        return leftturn([], B + 1, [])                         # walk of B x against the blank end
    if L[-1] == '|':
        # the head passes the | and runs on through the block before it
        L1 = L[:-1]
        if L1 and isinstance(L1[-1], int): return leftturn(L1[:-1], L1[-1], [B] + rest)
        if len(L) >= 3 and L1[-1] == '|' and isinstance(L[-3], int) and L[-3] >= 1:
            # Q | | B: the two | fuse into a y one unit to the left, and the head sweeps right again
            return sweep(L[:-3] + [L[-3] - 1, 'y'], [B + 1] + rest)
        raise Unknown('merge under | |', L)
    if L[-1] == 'y':
        # the y turns into | | and the head sweeps right from there; it comes back as a pinch with K = 0
        return sweep(L[:-1] + ['|', '|'], [B + 1] + rest)
    raise Unknown('merge under', L)

def f(n, maxn=10**7):
    """Ones of the next single tape after the single tape with n ones."""
    s = ('EV2', [n - 1])
    for _ in range(maxn):
        s = step(s)
        if s[0] == 'HALT': return None
        if s[0] == 'EV2' and len(s[1]) == 1: return s[1][0] + 1
    raise Unknown('long')

if __name__ == '__main__':
    import sys
    n = int(sys.argv[1]); s = ('EV2', [n - 1])
    for i in range(int(sys.argv[2]) if len(sys.argv) > 2 else 60):
        print(s); s = step(s)
        if s[0] == 'HALT' or (s[0] == 'EV2' and len(s[1]) == 1): print(s); break
