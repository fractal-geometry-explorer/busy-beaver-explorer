"""Token engine for 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: a configuration is
    L (list of tokens, tape order, blank beyond)  q>  R (list of tokens, nearest first, blank beyond)
a token is (word, n): the word (tuple of bits in tape order) repeated n times.  The map applies proved rules:
a rule matches the tokens next to the head (a window), each pattern token (w, k, c) standing for
w^(c + k*v) with a fresh variable v (k = 0: exactly w^c), and replaces the window by tokens whose counts are
linear in the variables.  An additive rule (same shape after the move, one count shrinking) may be applied
many times at once.  Rules are learned here with symtm (bbtools) and proved in Lean.
"""
import sys
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
from bbtools.symtm import Rep, Ctx, Blank, Lin, Config, TouchContext, NeedSplit, Halted

MACH = "1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
M = symtm.Machine.parse(MACH)
ST = "ABCDEF"


# ------------------------------------------------------------------ tokens
def prim(w):
    """primitive root of a word and its exponent"""
    n = len(w)
    for d in range(1, n + 1):
        if n % d == 0 and w[:d] * (n // d) == w:
            return w[:d], n // d
    return w, 1


def norm(toks):
    """drop empty tokens, primitive words, merge equal neighbours (tape order)"""
    out = []
    for w, n in toks:
        if n == 0 or len(w) == 0:
            continue
        p, k = prim(tuple(w))
        n = n * k
        if out and out[-1][0] == p:
            out[-1] = (p, out[-1][1] + n)
        else:
            out.append((p, n))
    return out


def bits(toks):
    return [b for w, n in toks for _ in range(n) for b in w]


def tstr(toks):
    return ' '.join(''.join(map(str, w)) + ('' if n == 1 else '^%d' % n) for w, n in toks)


def cstr(c):
    L, q, R = c
    return tstr(L) + ' ' + q + '> ' + tstr(R)


def from_bits(s):
    """greedy run-length tokens of a bit list: words 0111, 01, 1, 0"""
    out = []
    i = 0
    while i < len(s):
        for w in ((0, 1, 1, 1), (0, 1), (1,), (0,)):
            if tuple(s[i:i + len(w)]) == w:
                out.append((w, 1))
                i += len(w)
                break
    return norm(out)


def start_cfg(bl):
    """E> 0 1 a^x0 110 a^x1 ... (head on the first 0)"""
    s = [0, 1] + [0, 1] * bl[0]
    for x in bl[1:]:
        s += [1, 1, 0] + [0, 1] * x
    return ([], 'E', from_bits(s))


# ------------------------------------------------------------------ rules
class Rule:
    """q, lp, rp: pattern tokens (w, k, c) in tape order for lp, nearest first for rp; lb/rb: the window reaches
    blank tape on that side; q2, le, re: result tokens (w, Lin) ; vars named v0, v1, ... in pattern order.
    nsteps: Lin.  iter: None or (var, delta dict) for additive rules."""

    def __init__(self, name, q, lp, lb, rp, rb, q2, le, re, nsteps, lean=None):
        self.name, self.q, self.lp, self.lb, self.rp, self.rb = name, q, lp, lb, rp, rb
        self.q2, self.le, self.re, self.nsteps, self.lean = q2, le, re, nsteps, lean
        self.iter = None

    def nvars(self):
        return sum(1 for (w, k, c) in self.lp + self.rp if k)

    def __repr__(self):
        def ps(p):
            return ' '.join(''.join(map(str, w)) + '^' + (('%d' % c) if not k else
                            (('v' if k == 1 else '%dv' % k) + ('+%d' % c if c else ''))) for w, k, c in p)
        def es(e):
            return ' '.join(''.join(map(str, w)) + '^(' + str(n) + ')' for w, n in e)
        return '%s: %s%s %s> %s%s  ->  %s %s> %s' % (self.name, '| ' if self.lb else '', ps(self.lp), self.q,
                                                       ps(self.rp), ' |' if self.rb else '', es(self.le), self.q2, es(self.re))


def match_tok(p, t):
    (w, k, c), (tw, n) = p, t
    if tuple(w) != tuple(tw):
        return None
    if k == 0:
        return () if n == c else None
    if n < c or (n - c) % k:
        return None
    return ((n - c) // k,)


def match(rule, cfg):
    """returns (vals, Lrest, Rrest) or None"""
    L, q, R = cfg
    if q != rule.q:
        return None
    nl, nr = len(rule.lp), len(rule.rp)
    if len(L) < nl or len(R) < nr:
        return None
    if rule.lb and len(L) != nl:
        return None
    if rule.rb and len(R) != nr:
        return None
    vals = []
    for p, t in zip(rule.lp, L[len(L) - nl:]):
        m = match_tok(p, t)
        if m is None:
            return None
        vals += m
    for p, t in zip(rule.rp, R[:nr]):
        m = match_tok(p, t)
        if m is None:
            return None
        vals += m
    return vals, L[:len(L) - nl], R[nr:]


def ev(lin, vals):
    return lin.k + sum(a * vals[int(v[1:])] for v, a in lin.c.items())


def apply(rule, cfg, times=1):
    m = match(rule, cfg)
    if m is None:
        return None
    vals, Lr, Rr = m
    if times > 1:
        v, d = rule.iter
        vals = list(vals)
        for i in range(len(vals)):
            vals[i] += d.get(i, 0) * (times - 1)
    L = norm(Lr + [(w, ev(n, vals)) for w, n in rule.le])
    R = norm([(w, ev(n, vals)) for w, n in rule.re] + Rr)
    return (L, rule.q2, R), ev(rule.nsteps, vals)


# ------------------------------------------------------------------ concrete simulation (for checking)
TR = {}
for i, g in enumerate(MACH.split('_')):
    for r in (0, 1):
        t = g[3 * r:3 * r + 3]
        TR[(ST[i], r)] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, t[2])


def sim_round(bl, maxn=10 ** 8):
    """one round on the plain machine from the left-end tape of bl, to the next left-end visit.
    returns (list or 'halt', steps)"""
    L, q, R = start_cfg(bl)
    s = bits(R)
    tape = {i: 1 for i, b in enumerate(s) if b}
    h, n = 0, 0
    while n < maxn:
        t = TR[(q, tape.get(h, 0))]
        if t is None:
            return 'halt', n
        w, d, q = t
        if w:
            tape[h] = 1
        else:
            tape.pop(h, None)
        h += d
        n += 1
        if q == 'E' and h < min(tape):
            lo, hi = h, max(tape)
            return parse_left_end([tape.get(i, 0) for i in range(lo, hi + 1)]), n
    return 'timeout', n


def parse_left_end(s):
    """bits 0 1 a^x0 110 a^x1 ... -> list, or None"""
    if s[:2] != [0, 1]:
        return None
    i, bl = 2, [0]
    while i < len(s):
        if s[i:i + 2] == [0, 1]:
            bl[-1] += 1
            i += 2
        elif s[i:i + 3] == [1, 1, 0]:
            bl.append(0)
            i += 3
        else:
            return None
    return bl


def cfg_to_list(c):
    L, q, R = c
    if L or q != 'E':
        return None
    return parse_left_end(bits(R))


# ------------------------------------------------------------------ learning
BIG = 2


def lnorm(toks):
    """symbolic norm: tokens (word, Lin)"""
    out = []
    for w, n in toks:
        n = symtm.lin(n)
        if n.is_zero() or not w:
            continue
        p, k = prim(tuple(w))
        n = k * n
        if out and out[-1][0] == p:
            out[-1] = (p, out[-1][1] + n)
        else:
            out.append((p, n))
    return out


def sym_tokens(seq):
    """symtm tokens (no Ctx/Blank) -> (word, Lin); maximal runs of literal cells (and constant repeats) are
    regrouped greedily into the words 0111, 01, 1, 0 (the same tape term up to unfolding)"""
    out = []
    buf = []

    def flush():
        for w, n in from_bits_raw(buf):
            out.append((w, Lin(n)))
        buf.clear()
    for t in seq:
        if isinstance(t, int):
            buf.append(t)
        elif isinstance(t, Rep) and t.n.is_const():
            buf.extend(list(t.word) * t.n.k)
        elif isinstance(t, Rep):
            flush()
            out.append((tuple(t.word), t.n))
        else:
            raise ValueError(t)
    flush()
    return out


def from_bits_raw(s):
    """greedy tokens of a bit list, equal words merged (constant counts)"""
    out = []
    i = 0
    while i < len(s):
        for w in ((0, 1, 1, 1), (0, 1), (1,), (0,)):
            if tuple(s[i:i + len(w)]) == w:
                if out and out[-1][0] == w:
                    out[-1] = (w, out[-1][1] + 1)
                else:
                    out.append((w, 1))
                i += len(w)
                break
    return out


def pat_sym(p, i, side):
    """pattern token -> symtm tokens (tape order), using variable name v{i}"""
    w, k, c = p
    if k == 0:
        return [Rep(tuple(w), Lin(c))]
    far = Rep(tuple(w) * k, Lin('v%d' % i))
    near = [Rep(tuple(w), Lin(c))] if c else []
    return [far] + near if side == 'l' else near + [far]


def lhs_lin(p, i):
    w, k, c = p
    return (tuple(w), Lin(c) if k == 0 else (k * Lin('v%d' % i) + c))


def at_dr(c):
    return ST[c.state] == 'D' and all(t == 0 or isinstance(t, Blank) for t in c.right) and isinstance(c.right[-1], Blank)


def at_le(c):
    return ST[c.state] == 'E' and all(t == 0 or isinstance(t, Blank) for t in c.left) and isinstance(c.left[0], Blank)


class LearnFail(Exception):
    pass


def try_rule(q, lp, lb, rp, rb, name='r', max_moves=4000):
    """symbolic run from the window; returns Rule or raises NeedSplit/LearnFail"""
    vi = 0
    left = [Blank() if lb else Ctx('L')]
    idx = []
    for p in lp:
        left += pat_sym(p, vi, 'l')
        idx.append(vi if p[1] else None)
        vi += 1 if p[1] else 0
    right = []
    for p in rp:
        right += pat_sym(p, vi, 'r')
        vi += 1 if p[1] else 0
    right.append(Blank() if rb else Ctx('R'))
    start = Config(left, ST.index(q), right)
    cfg = start.copy()
    trace = []
    halted = False
    try:
        symtm.run(M, cfg, lambda c: (not c.steps.is_zero()) and (at_dr(c) or at_le(c)), max_moves=max_moves,
                  trace=trace)
    except TouchContext:
        if not trace:
            raise LearnFail('no move')
        cfg = trace[-1][2] if trace[-1][0] != 'cross' else trace[-1][2]
    except Halted:
        halted = True
    except RuntimeError as e:
        raise LearnFail(str(e))
    fin = cfg
    if not halted and fin.steps.is_zero():
        raise LearnFail('no steps')
    fl = fin.left[1:]
    fr = fin.right[:-1]
    le = sym_tokens(fl)
    re_ = sym_tokens(fr)
    r = Rule(name, q, lp, lb, rp, rb, None if halted else ST[fin.state], le, re_, fin.steps)
    r.start, r.fin = start, fin
    r.halt = halted
    return r


def learn(cfg, kL=2, kR=3, name='r', verbose=False):
    L, q, R = cfg
    if not R and q == 'D':
        lw, lb, rw, rb = L, True, [], True
    else:
        lw = L[max(0, len(L) - kL):]
        lb = len(lw) == len(L)
        rw = R[:kR]
        rb = len(rw) == len(R)
    pats_l = [[w, 1, 0] if n >= BIG else [w, 0, n] for w, n in lw]
    pats_r = [[w, 1, 0] if n >= BIG else [w, 0, n] for w, n in rw]
    conc = [n for w, n in lw] + [n for w, n in rw]
    for attempt in range(200):
        allp = pats_l + pats_r
        try:
            r = try_rule(q, [tuple(p) for p in pats_l], lb, [tuple(p) for p in pats_r], rb, name)
            r.iter = additive(r)
            return r
        except NeedSplit as e:
            rep = e.args[0]
            vs = list(rep.n.c)
            if not vs:
                raise LearnFail('constant split?')
            v = int(vs[0][1:])
            # find pattern with that var
            j = [i for i, p in enumerate(allp) if p[1]]
            p = allp[j[v]]
            n = conc[allp.index(p)] if False else None
            pos = j[v]
            n = conc[pos]
            # next candidate form for this count: (1, c) c <= 6, then (2, r), (2, r+2), (2, r+4), then (4, ...)
            k, c = p[1], p[2]
            if k == 1 and c < 6 and c + 1 <= n:
                p[2] = c + 1
            elif k == 1:
                p[1], p[2] = 2, n % 2
            elif k == 2 and c + 2 <= n and c < 6:
                p[2] = c + 2
            elif k == 2:
                p[1], p[2] = 4, n % 4
            elif k == 4 and c + 4 <= n and c < 8:
                p[2] = c + 4
            else:
                p[1], p[2] = 0, n
            if verbose:
                print('split', pos, p)
    raise LearnFail('too many splits')


def additive(r):
    """if the result has the shape of the window again with counts shifted, return (var, deltas)"""
    if r.halt or r.q2 != r.q or r.lb != r.lb:
        return None
    nl = len(r.lp)
    lhs_l = lnorm([lhs_lin(p, i) for i, p in enumerate_vars(r.lp, 0)])
    nv = sum(1 for p in r.lp if p[1])
    lhs_r = lnorm([lhs_lin(p, i) for i, p in enumerate_vars(r.rp, nv)])
    rl, rr = lnorm(r.le), lnorm(r.re)
    if [w for w, _ in rl] != [w for w, _ in lhs_l] or [w for w, _ in rr] != [w for w, _ in lhs_r]:
        return None
    # require token-by-token correspondence with the pattern (no merges)
    if len(lhs_l) != len(r.lp) or len(lhs_r) != len(r.rp):
        return None
    deltas = {}
    for (w, a), (_, b), p in zip(lhs_l + lhs_r, rl + rr, r.lp + r.rp):
        d = b - a
        if not d.is_const():
            return None
        if p[1] == 0:
            if d.k != 0:
                return None
            continue
        v = int(list(a.c)[0][1:])
        if d.k % p[1]:
            return None
        deltas[v] = d.k // p[1]
    neg = [v for v, d in deltas.items() if d < 0]
    if len(neg) != 1 or deltas[neg[0]] != -1:
        return None
    return neg[0], deltas


def enumerate_vars(pats, start):
    i = start
    out = []
    for p in pats:
        out.append((i, p))
        if p[1]:
            i += 1
    return out


# ------------------------------------------------------------------ driving
def run_round(bl, rules, learn_new=True, maxmoves=10000, verbose=False, kL=2, kR=3):
    """apply rules from the left-end tape of bl until the next left-end tape. returns (list or 'halt', moves, steps)"""
    c = start_cfg(bl)
    steps = 0
    for mv in range(maxmoves):
        if mv and c[1] == 'E' and not c[0]:
            return cfg_to_list(c), mv, steps
        for r in rules:
            m = match(r, c)
            if m is not None:
                break
        else:
            if not learn_new:
                return ('stuck', c), mv, steps
            r = learn(c, kL=kL, kR=kR, name='r%d' % len(rules))
            rules.append(r)
            if verbose:
                print('NEW', r, ' iter', r.iter)
        if r.halt:
            return 'halt', mv, steps
        times = 1
        if r.iter:
            v, d = r.iter
            times = m[0][v] + 1
        c, n = apply(r, c, times)
        steps += n if times == 1 else 0
        if verbose:
            print('  ', r.name, 'x%d' % times if times > 1 else '', cstr(c))
    return ('moves', c), maxmoves, steps
