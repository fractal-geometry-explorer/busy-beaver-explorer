"""Sim5: Sim4 plus chain skipping.  A round whose first cursor sits behind a chain  m | x1 | x2 | ... | xk | a C
with every xi >= 2 leaves the chain unchanged (lean/CoreSeps.lean, round_sep: the right pass and the left pass over
each `| xi` cancel); only m, the cursor and what is right of it change.  So the round is simulated on the window
m | xk | a C ..., and the chain's steps are added: each `| x` costs ALPHA + BETA*x steps per round.  The constants
are measured on test tapes at start (and must be the same for every tape tried), and every CHECK-th skipped round is
also run in full and compared, tape and steps."""
from tok import SEP, norm, round_ as tround
from sim4 import Sim4, cp, U
SX = SEP  # [0,[1],1,0]
CHECK = 500

def chain_len(t):
    """number k of leading (SEP, [x]) pairs after t[0] with x >= 2."""
    k = 0; i = 1; n = len(t)
    while i + 4 < n and t[i] == 0 and t[i+1] == [1] and t[i+2] == 1 and t[i+3] == 0 and type(t[i+4]) is list and t[i+4][0] >= 2:
        k += 1; i += 5
    return k

def calibrate():
    import itertools
    res = {}
    for x in (2, 3, 7, 20):
        for k in (1, 2, 5):
            for tail in ([[5], 1, [6], 0, [1], 1, 0, [3]], [[4], 0, [7], 0, [1], 1, 0, [2]]):
                full = norm([[30]] + (SX + [[x]]) * k + SX + tail)
                win = norm([[30]] + SX + tail)
                f, sf = tround(full); w, sw = tround(win)
                assert f[:1] == [[29]] and w[:1] == [[29]]
                assert f == norm([[29]] + (SX + [[x]]) * k + w[1:]), (x, k)
                res[(x, k)] = (sf - sw) / k
    # cost per chain element linear in x
    a = res[(2, 1)]; b = (res[(3, 1)] - res[(2, 1)])
    for (x, k), c in res.items():
        assert c == a + b * (x - 2), ((x, k), c, a, b)
    return a - 2 * b, b

def canon(toks, pend):
    K = 0; n = len(toks)
    while n >= 5 * (K + 1) and toks[n - 5 * (K + 1):n - 5 * K] == U: K += 1
    return toks[:n - 5 * K], K + (pend or 0)

class Sim5(Sim4):
    def __init__(s):
        Sim4.__init__(s); s.ALPHA, s.BETA = calibrate(); s.skips = 0; s.checks = 0
    def explicit(s):
        t = s.main
        k = chain_len(t) if t and type(t[0]) is list and t[0][0] >= 4 else 0
        if k >= 4:
            keep = 1
            sk = k - keep
            cut = 1 + 5 * sk
            chain = t[1:cut]
            win = [t[0][:]] + t[cut:]
            m0 = t[0][0]
            # simulate the window round with the tail
            saveM, saveK = s.main, s.K
            s.main = win
            new, st = s.round_()
            s.main = saveM
            if new is not None and type(new[0]) is list and new[0][0] == m0 - 1 and new[1:1+4] == SX:
                cost = sum(s.ALPHA + s.BETA * chain[i][0] for i in range(4, len(chain), 5))
                newfull = [new[0]] + chain + new[1:]
                s.skips += 1
                if s.skips % CHECK == 0:
                    pw = s._pendK
                    ref, st2 = s.round_()
                    pr = s._pendK; s._pendK = pw
                    s.checks += 1
                    if canon(ref, pr) != canon(newfull, pw) or st2 != st + cost:
                        raise AssertionError(f'chain skip disagrees at round {s.rounds}: steps {st2} vs {st + cost}')
                s.steps += int(cost) + st; s.rounds += 1
                s.compress(newfull)
                return True
        return Sim4.explicit(s)


def norm_ns(toks):
    """tok.norm without stripping trailing zeros."""
    out = []
    for x in toks:
        if type(x) is list:
            if x[0] == 0: continue
            if out and type(out[-1]) is list: out[-1] = [out[-1][0] + x[0]]
            else: out.append([x[0]])
        elif x == 1 and out and out[-1] == 0:
            out.pop()
            if out and type(out[-1]) is list: out[-1] = [out[-1][0] + 1]
            else: out.append([1])
        else:
            out.append(x)
    return out


def fast_round(s):
    """Sim3.round_ with the normalisation done only at the junction of the simulated prefix and the rest."""
    from tok import PEng, Need
    mat = 0; p = 8
    while True:
        view = s.main + cp(U) * mat if mat else s.main
        if p >= len(view) and mat < s.K:
            mat = min(s.K, max(8, 2 * mat)); continue
        whole = p >= len(view)
        e = PEng(); e.whole = whole
        for x in reversed(view[:p]): e.R.append([x[0]] if type(x) is list else x)
        try: ok = e.run_event()
        except Need: p *= 2; continue
        if not ok: return None, e.steps
        new = [([x[0]] if type(x) is list else x) for x in reversed(e.R)]
        rest = view[p:]
        if len(rest) > 3:
            out = norm_ns(new + rest[:3]) + rest[3:]
        else:
            out = norm(new + rest)
        # the unmaterialised part of the `| 1` tail stays a count: compress() adds it back to K
        s._pendK = s.K - mat
        if not out and s._pendK:
            out = norm(cp(U) * 8); s._pendK -= 8
        return out, e.steps


def compress5(s, toks):
    pend = getattr(s, '_pendK', None)
    if pend is None:
        return Sim4.compress(s, toks)
    s._pendK = None
    K = 0; n = len(toks)
    while n >= 5 * (K + 1) + 5 and toks[n - 5 * (K + 1):n - 5 * K] == U: K += 1
    tot = K + pend; keep = min(tot, 8)
    if keep <= K:
        s.main = toks[:n - 5 * (K - keep)] if K - keep else toks
    else:
        s.main = toks + cp(U) * (keep - K)
    s.K = tot - keep

Sim5.compress = compress5

Sim5.round_ = fast_round


_pj = Sim4.pure_jump
def pure_jump5(s):
    t = s.main
    if not t or type(t[0]) is not list or t[0][0] < 12: return False
    if t.count(0) != 2 * t.count(1): return False     # a separator has two 0s and one 1; any other cell breaks this
    return _pj(s)
Sim5.pure_jump = pure_jump5
