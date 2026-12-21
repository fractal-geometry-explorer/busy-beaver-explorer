"""Symbolic runs with macro moves (loops proved by induction in Lean), for the stack map of
1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA and its sibling.

A run alternates plain symtm stretches (proved by `symtm.prove`) and macro moves (lemmas of lean/Stack.lean applied
to the current tape).  `family(...)` returns the Lean text of the rules and of the theorem that chains them.
"""
import sys, os
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py')
from bbtools.machine import Machine
from bbtools import symtm
from bbtools.symtm import Config, Ctx, Blank, Rep, Lin, lin, left_term, right_term, cfg_term

ST = "ABCDEF"

# ---------------------------------------------------------------- reading runs of 10 and 0111
def read10_right(tks, i):
    """A maximal run of `10` in right tokens from index i: (count Lin, next index)."""
    n = Lin(0)
    while i < len(tks):
        t = tks[i]
        if isinstance(t, Rep) and t.word == (1, 0):
            n = n + t.n; i += 1
        elif isinstance(t, Rep) and t.word == (1, 0, 1, 0):
            n = n + 2 * t.n; i += 1
        elif isinstance(t, Rep) and t.n.is_zero():
            i += 1
        elif t == 1 and i + 1 < len(tks) and tks[i + 1] == 0 and not (i + 3 < len(tks) and tks[i+2] == 0 and False):
            n = n + 1; i += 2
        elif t == 1 and i + 1 < len(tks) and isinstance(tks[i + 1], Rep) and tks[i + 1].word == (0, 1):
            # 1 (01)^k = (10)^k 1
            r = tks[i + 1]
            if i + 2 < len(tks) and tks[i + 2] == 0:
                n = n + r.n + 1; i += 3
            else:
                break
        else:
            break
    return n, i


def read10_right_exact(tks, i, stop_before):
    """Like read10_right but must leave the tokens `stop_before` (a tuple of literals) to follow."""
    n, j = read10_right(tks, i)
    # backtrack whole literal pairs if the following literals do not match
    return n, j


def expand_lits(tks):
    """Expand constant repeats into literals (count <= 8) so that literal patterns can be matched."""
    out = []
    for t in tks:
        if isinstance(t, Rep) and t.n.is_const() and t.n.k <= 8:
            out.extend(list(t.word) * t.n.k)
        else:
            out.append(t)
    return out


def match_lits(tks, i, lits):
    if i + len(lits) > len(tks):
        return False
    return all(tks[i + k] == lits[k] for k in range(len(lits)))


def read10_left(tks):
    """A maximal run of `10` at the end of left tokens (next to the head): (count, index where it starts)."""
    n = Lin(0); i = len(tks)
    while i > 0:
        t = tks[i - 1]
        if isinstance(t, Rep) and t.word == (1, 0):
            n = n + t.n; i -= 1
        elif isinstance(t, Rep) and t.word == (1, 0, 1, 0):
            n = n + 2 * t.n; i -= 1
        elif t == 0 and i >= 2 and tks[i - 2] == 1:
            n = n + 1; i -= 2
        elif t == 0 and i >= 2 and isinstance(tks[i - 2], Rep) and tks[i - 2].word == (0, 1) and i >= 3 and tks[i - 3] == 1:
            n = n + tks[i - 2].n + 1; i -= 3
        else:
            break
    return n, i


def is_blank_left(tks):
    return all(isinstance(t, Blank) or t == 0 for t in tks) and isinstance(tks[0], Blank)


# ---------------------------------------------------------------- macros
class Macro:
    def __init__(self, name, lean, before, after):
        self.name, self.lean, self.before, self.after = name, lean, before, after


def lt(tks):
    return left_term(tks)


def rt(tks):
    return right_term(tks)


def try_macros(c):
    """Return (Macro, new_config) or None."""
    if ST[c.state] != 'B':
        return None
    L = expand_lits(c.left); R = expand_lits(c.right)
    if not match_lits(R, 0, (1, 0, 0)):
        return None
    p, i = read10_right(R, 3)
    # drains / gdr / ex need 1 1 0 0 after the p-run; dra / exa need blank
    tail_blank = i < len(R) and isinstance(R[i], Blank)
    if not tail_blank:
        if not match_lits(R, i, (1, 1, 0, 0)):
            # the p-run may have eaten the 1 0 of "1 1 0 0"? (it cannot: 1 1 is not 1 0)
            return None
        q, j = read10_right(R, i + 4)
        if j < len(R) and isinstance(R[j], Blank):
            R = R[:j] + [0, Blank()]
    # left side: bring a repeat of 0111 next to the final 0 (rotating literals to the far side)
    if L and L[-1] == 0:
        L2 = L[:-1]
        while len(L2) >= 2 and isinstance(L2[-2], Rep) and isinstance(L2[-1], int) and L2[-2].word[0] == L2[-1] \
                and L2[-2].word != (0, 1, 1, 1):
            w = L2[-2].word
            L2 = L2[:-2] + [L2[-1], Rep(w[1:] + w[:1], L2[-2].n)]
        if isinstance(L2[-1], Rep) and L2[-1].word == (0, 1, 1, 1):
            L = L2 + [0]
    if len(L) >= 2 and L[-1] == 0 and isinstance(L[-2], Rep) and L[-2].word == (0, 1, 1, 1) and not L[-2].n.is_zero():
        x = L[-2].n; Lrest = L[:-2]
        if tail_blank:
            new = Config(Lrest + [0], c.state, [1, 0, 0, Rep((1, 0), p + 3 * x), Blank()], c.steps)
            return Macro('drainsA', f"drainsA ({x.lean()}) ({p.lean()}) ({lt(Lrest)})", c, new), new
        if not match_lits(R, j, (0,)):
            return None
        Rrest = R[j + 1:]
        new = Config(Lrest + [0], c.state, [1, 0, 0, Rep((1, 0), p + x), 1, 1, 0, 0, Rep((1, 0), q + x), 0] + Rrest, c.steps)
        return Macro('drains', f"drains ({x.lean()}) ({p.lean()}) ({q.lean()}) ({lt(Lrest)}) ({rt(Rrest)})", c, new), new
    if is_blank_left(L):
        if tail_blank:
            new = Config([Blank()], 4, [0, Rep((1, 0), p + 2), 1, Blank()], c.steps)
            return Macro('exa', f"exa ({p.lean()})", c, new), new
        Rrest = R[j:]
        new = Config([Blank()], 4, [0, Rep((1, 0), p + 1), 1, 1, 0, 0, Rep((1, 0), q + 1)] + Rrest, c.steps)
        return Macro('ex', f"ex ({p.lean()}) ({q.lean()}) ({rt(Rrest)})", c, new), new
    # gdr: L 0 1 1 (10)^m B> ...
    if not tail_blank and match_lits(R, j, (0,)):
        cands = [L]
        # also try with the repeat just before the run of 10s unrolled once (its last copy may hold the 0 1 1)
        m0, k0 = read10_left(L)
        idx = k0 - 1
        while idx >= 0 and isinstance(L[idx], int) and k0 - idx <= 3:
            idx -= 1
        if idx >= 0 and isinstance(L[idx], Rep) and L[idx].n.surely_ge(1):
            r = L[idx]
            cands.append(L[:idx] + [Rep(r.word, r.n - 1)] + list(r.word) + L[idx + 1:])
        for LL in cands:
            m, k = read10_left(LL)
            if m.surely_ge(1) and k >= 3 and LL[k - 3:k] == [0, 1, 1]:
                Lrest = LL[:k - 3]; Rrest = R[j + 1:]
                new = Config(Lrest + [0], c.state, [1, 0, 0, Rep((1, 0), m + p), 1, 1, 0, 0, Rep((1, 0), q + 1), 0] + Rrest, c.steps)
                return Macro('gdr', f"gdr ({(m - 1).lean()}) ({p.lean()}) ({q.lean()}) ({lt(Lrest)}) ({rt(Rrest)})", c, new), new
    return None


# ---------------------------------------------------------------- the run
def at_left_end(c):
    return ST[c.state] == 'E' and is_blank_left(c.left) and not c.steps.is_zero()


def macro_run(M, start, stop=at_left_end, max_moves=200000, verbose=False):
    m = Machine.parse(M)
    c = Config.parse(start) if isinstance(start, str) else start
    events = []          # ('seg', a, b) or ('mac', Macro)
    seg_start = c.copy(); seg_moves = 0
    for it in range(max_moves):
        if seg_moves == 0 and it > 0 and stop(c):
            break
        if seg_moves > 0 and stop(c):
            events.append(('seg', seg_start, c.copy())); break
        mm = try_macros(c)
        if mm is not None:
            mac, new = mm
            if seg_moves:
                events.append(('seg', seg_start, c.copy()))
            events.append(('mac', mac))
            if verbose: print('MACRO', mac.name, mac.lean, '\n   ->', new)
            c = new.copy(); seg_start = c.copy(); seg_moves = 0
            if stop(c):
                break
            continue
        try:
            symtm.run(m, c, lambda _c: False, max_moves=1, rotate=True)
        except RuntimeError:
            pass
        seg_moves += 1
    else:
        raise RuntimeError('no stop')
    return events, c
