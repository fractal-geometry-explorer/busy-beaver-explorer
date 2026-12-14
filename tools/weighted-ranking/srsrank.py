"""Search for termination proofs of a head-centred prefix rewriting system with k-gram weighted
potentials found by linear programming (the technique of DeepMind's cryptids PR 108, where Z3 found the weights).

Two proof shapes:
  prove()             relative termination: Phi_1 >= 0 never increases and strictly drops on some rules;
                      drop those rules and repeat.
  prove_far_staged()  DeepMind's nested induction on the far end of the right word: Phi never increases,
                      and strictly drops on every step that touches the last cell before the right end
                      (instances whose right context is empty). Staged: Phi_i only has to be non-increasing
                      on the instances not yet removed by Phi_1..Phi_{i-1}.

A configuration is (mode, L, R): L and R are the words left and right of the head, nearest cell first,
each padded on the far side by its end symbol (EL, ER) forever. A rule (m, Lp, Rp, m2, Lq, Rq) applies
when L starts with Lp and R starts with Rp, and replaces those prefixes by Lq and Rq. A pattern may end
with the end symbol (then it matches only at the end, and the replacement must end with it too).

Potential: Phi = sum over left cells of WL[cell, next k cells farther out] + same on the right
+ H[mode, first k cells of L, first k cells of R]; end cells weigh 0; all weights >= 0.
"""
import itertools, sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def ctxs(alpha, end, k):
    out = []
    for j in range(k + 1):
        for w in itertools.product(alpha, repeat=j):
            out.append(tuple(w) + (end,) * (k - j))
    return out

class Prob:
    def __init__(s, modes, alpha, EL, ER, rules, k, per=1):
        s.modes, s.alpha, s.EL, s.ER, s.rules, s.k, s.per = modes, alpha, EL, ER, rules, k, per
        s.var = {}
        s.inst = []   # (rule index, delta dict, right context is empty)
        for ri, (m, Lp, Rp, m2, Lq, Rq) in enumerate(rules):
            cl = [()] if Lp and Lp[-1] == EL else ctxs(alpha, EL, k)
            cr = [()] if Rp and Rp[-1] == ER else ctxs(alpha, ER, k)
            for a in cl:
              for pa in s.phases(a):
                for b in cr:
                  for pb in s.phases(b):
                    bef = s.terms(m, tuple(Lp) + a, len(Lp), tuple(Rp) + b, len(Rp), pa, pb)
                    aft = s.terms(m2, tuple(Lq) + a, len(Lq), tuple(Rq) + b, len(Rq), pa, pb)
                    d = dict(aft)
                    for v, c in bef.items():
                        d[v] = d.get(v, 0) - c
                    d = {v: c for v, c in d.items() if c}
                    s.inst.append((ri, d, all(x == ER for x in b)))
    def phases(s, ctx):
        # phase of the first context cell = number of real cells beyond it, mod per
        if s.per == 1: return [0]
        real = [x for x in ctx if x not in (s.EL, s.ER)]
        if len(real) < len(ctx) or not ctx: return [max(len(real) - 1, 0) % s.per if real else 0]
        return list(range(s.per))
    def terms(s, m, L, nl, R, nr, pa=0, pb=0):
        k = s.k
        def ph(W, i, n, p0):
            # phase of cell i of the (pattern + context) word; context starts at n
            realctx = [x for x in W[n:] if x not in (s.EL, s.ER)]
            base = p0 + 1 if realctx else 0   # phase of the cell just before the context
            return (base + (n - 1 - i)) % s.per
        L = tuple(L) + ((s.EL,) * (k + 1) if L and L[-1] == s.EL else ())
        R = tuple(R) + ((s.ER,) * (k + 1) if R and R[-1] == s.ER else ())
        t = {}
        def add(key):
            t[key] = t.get(key, 0) + 1
        for i in range(nl):
            if L[i] != s.EL:
                add(('L', ph(L, i, nl, pa)) + L[i:i + k + 1])
        for i in range(nr):
            if R[i] != s.ER:
                add(('R', ph(R, i, nr, pb)) + R[i:i + k + 1])
        hl = ph(L, -1, nl, pa) if s.per > 1 else 0
        hr = ph(R, -1, nr, pb) if s.per > 1 else 0
        add(('H', m, hl, hr) + L[:k] + ('|',) + R[:k])
        return t
    def solve(s, active, cap=200, far=False):
        vars_ = {}
        for _, d, _e in s.inst:
            for v in d:
                vars_.setdefault(v, len(vars_))
        nv = len(vars_)
        act = sorted(active)
        eps = {r: nv + i for i, r in enumerate(act)}
        n = nv + len(act)
        rows = [(ri, d, e) for ri, d, e in s.inst if ri in active]
        A = lil_matrix((len(rows), n))
        for j, (ri, d, e) in enumerate(rows):
            for v, c in d.items():
                A[j, vars_[v]] += c
            if e or not far:
                A[j, eps[ri]] = 1
        c = np.zeros(n); c[nv:] = -1
        bounds = [(0, cap)] * nv + [(0, 1)] * len(act)
        res = linprog(c, A_ub=A.tocsr(), b_ub=np.zeros(len(rows)), bounds=bounds, method='highs')
        if res.status != 0:
            return None
        x = res.x
        sol = {v: x[i] for v, i in vars_.items()}
        strict = {r for r in act if x[eps[r]] > 0.5}
        return sol, strict
    def verify(s, sol, active, strict, den=1000):
        q = {v: Fraction(round(x * den), den) for v, x in sol.items()}
        for v in q:
            if q[v] < 0: return None
        for ri, d, e in s.inst:
            if ri not in active: continue
            delta = sum(q.get(v, 0) * c for v, c in d.items())
            if delta > 0 or (ri in strict and (e or not s.far) and delta >= 0):
                return None
        # scale so that strict rules decrease by >= 1
        mind = min([-sum(q.get(v, 0) * c for v, c in d.items()) for ri, d, e in s.inst if ri in strict and (e or not s.far)])
        return {v: x / mind for v, x in q.items() if x}

def prove(p, names=None, log=print, far=False):
    p.far = far
    active = set(range(len(p.rules)))
    if far:
        r = p.solve(active, far=True)
        if r is None or r[1] != active:
            log(f"far-end potential: not found (strict for {len(r[1]) if r else 0} of {len(active)} rules)")
            return None, active
        for den in (1, 2, 4, 12, 60, 1000, 100000):
            q = p.verify(r[0], active, active, den)
            if q:
                log(f"far-end potential found: {len(q)} nonzero weights"); return [(sorted(active), q)], set()
        log("rounding failed"); return None, active
    stages = []
    while active:
        r = p.solve(active)
        if r is None or not r[1]:
            log(f"stuck with {len(active)} rules left: {sorted(names[i] if names else i for i in active)}")
            return None, active
        sol, strict = r
        q = None
        for den in (1, 2, 4, 12, 60, 1000, 100000):
            q = p.verify(sol, active, strict, den)
            if q: break
        if not q:
            log("rounding failed"); return None, active
        stages.append((sorted(strict), q))
        log(f"stage {len(stages)}: removes {sorted(names[i] if names else i for i in strict)}; {len(q)} nonzero weights")
        active -= strict
    return stages, set()

def mirror(rules):
    return [(m, Rp, Lp, m2, Rq, Lq) for (m, Lp, Rp, m2, Lq, Rq) in rules]

def prove_far_staged(p, cap=200, log=print, maxstages=20):
    """Far-end nested induction with lexicographic stages at the level of instances.
    Stage i: Phi_i >= 0, non-increasing on every instance not yet excluded, strictly decreasing on the
    far-end instances it marks; those are excluded afterwards (they can occur only finitely often)."""
    excl = set()
    far = [j for j, (_, _, e) in enumerate(p.inst) if e]
    stages = []
    vars_ = {}
    extra = []
    for d in [x[1] for x in p.inst] + extra:
        for v in d:
            vars_.setdefault(v, len(vars_))
    nv = len(vars_)
    while True:
        todo = [j for j in far if j not in excl]
        if not todo:
            log(f"done in {len(stages)} stages"); return stages
        rows = [j for j in range(len(p.inst)) if j not in excl]
        epsi = {j: nv + i for i, j in enumerate(todo)}
        n = nv + len(todo)
        A = lil_matrix((len(rows) + len(extra), n))
        for r, j in enumerate(rows):
            for v, c in p.inst[j][1].items():
                A[r, vars_[v]] += c
            if j in epsi: A[r, epsi[j]] = 1
        for r, d in enumerate(extra):
            for v, c in d.items():
                A[len(rows) + r, vars_[v]] += c
        c = np.zeros(n); c[nv:] = -1
        res = linprog(c, A_ub=A.tocsr(), b_ub=np.zeros(len(rows) + len(extra)), bounds=[(0, cap)] * nv + [(0, 1)] * len(todo), method='highs')
        if res.status != 0: log('LP failed'); return None
        strict = [j for j in todo if res.x[epsi[j]] > 0.5]
        if not strict:
            log(f"stuck: {len(todo)} far-end instances left"); p._left = todo; return None
        # exact check
        ok = None
        for den in (1, 2, 4, 12, 60, 1000, 100000):
            q = {v: Fraction(round(res.x[i] * den), den) for v, i in vars_.items()}
            good = True
            for j in rows:
                dl = sum(q[v] * cc for v, cc in p.inst[j][1].items())
                if dl > 0 or (j in strict and dl >= 0): good = False; break
            if good and any(sum(q[v] * cc for v, cc in d.items()) > 0 for d in extra): good = False
            if good: ok = q; break
        if not ok: log('rounding failed'); return None
        stages.append((strict, {v: x for v, x in ok.items() if x}))
        excl |= set(strict)
        log(f"stage {len(stages)}: {len(strict)} far-end instances strict, {len(todo) - len(strict)} left")
        if len(stages) >= maxstages: log('too many stages'); return None
