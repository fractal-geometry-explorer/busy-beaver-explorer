"""Budgets and potentials from recorded runs (event vectors), and affine event rules fitted from them.

A *trace* is a list of steps (kind, before, after), each before/after a dict of integer features of the
configuration at an event (counter values, gap sizes, 2^|word|, residue indicators ... whatever the caller
computes). Three questions:

* `potential(steps, names, mode)`: weights w with Phi = w.x such that each kind of step changes Phi as asked
  ('<=0' never increases, '<0' drops by >= 1, '>=0', '>0', '=0' or None for free), optionally Phi >= 0 at
  every recorded state. If none exists, the elastic LP names the step kinds whose combination forbids it,
  with an example step of each: the counterexample shape (a "cycle" of events that cannot be paid for).
* `separate(points, names, bad)`: one inequality a.x + c >= 0 true at every recorded point and false (<= -1)
  on a bad polyhedron or bad points: the candidate invariant that keeps the run away from a halt.
* `fit_rules(steps, names)`: for each kind, the exact affine map after = A.before + b if one fits every
  sample (checked exactly), with a guard learned from the samples (box and pairwise-difference bounds). The
  result is a `rules.System`, so `rules.synthesize` can look for an inductive budget. The learned guards are
  only as good as the samples: a budget found this way is a candidate until the rules are proved.

All answers are checked exactly against every recorded step (Fractions); the LP sees a deduplicated subset and
cutting planes add any violated rows (so traces of millions of events are fine).
"""
import random
from fractions import Fraction

import numpy as np

from .lp import LP
from .exact import rationalize, integerize
from .lin import Lin, parse_cons, fmt
from . import rules as R


def _vec(d, names):
    return tuple(int(d.get(n, 0)) for n in names)


SENSE = {"<=0": ("<=", 0), "<0": ("<=", -1), ">=0": (">=", 0), ">0": (">=", 1), "=0": ("==", 0)}


def potential(steps, names, mode, nonneg=False, bound=1000, integer=False, fix=None, max_rows=4000,
              verbose=True):
    """Find integer weights w (|w| <= bound). mode: dict kind -> '<=0' | '<0' | '>=0' | '>0' | '=0' | None,
    or a string applied to every kind. Returns (w dict, None) or (None, explanation)."""
    kinds = sorted({k for k, _, _ in steps})
    if isinstance(mode, str):
        mode = {k: mode for k in kinds}
    deltas = {}  # (kind, delta) -> example step index
    states = {}
    for i, (k, a, b) in enumerate(steps):
        va, vb = _vec(a, names), _vec(b, names)
        d = tuple(y - x for x, y in zip(va, vb))
        if mode.get(k):
            deltas.setdefault((k, d), i)
        if nonneg:
            states.setdefault(va, i)
            states.setdefault(vb, i)
    rows = [("step", k, d) for (k, d) in deltas] + [("state", "nonneg", s) for s in states]
    if verbose:
        print("  %d steps -> %d distinct (kind, change) rows, %d distinct states" %
              (len(steps), len(deltas), len(states)))

    def build(sub):
        P = LP()
        for n in names:
            lo, hi = (-bound, bound) if not (fix and n in fix) else (fix[n], fix[n])
            P.unknown("w:" + n, lo, hi, integer=integer)
            P.unknown("t:" + n, 0, bound)
            P.add({"t:" + n: 1, "w:" + n: -1}, ">=", 0, tag="abs")
            P.add({"t:" + n: 1, "w:" + n: 1}, ">=", 0, tag="abs")
        for kind_, k, vec in sub:
            co = {"w:" + n: v for n, v in zip(names, vec) if v}
            if kind_ == "step":
                s, r = SENSE[mode[k]]
                P.add(co, s, r, tag=(k, vec))
            else:
                P.add(co, ">=", 0, tag="nonneg")
        return P

    random.seed(1)
    sub = rows if len(rows) <= max_rows else random.sample(rows, max_rows)
    sub = list(sub)
    while True:
        P = build(sub)
        sol = P.solve(minimize={"t:" + n: 1 for n in names})
        if sol is None:
            return None, _dual_cycle(rows, mode, names, deltas, states, verbose)
        w = integerize(rationalize([sol["w:" + n] for n in names])) if not integer else \
            [round(sol["w:" + n]) for n in names]
        if not any(w):
            w = [0] * len(names)
        bad = [r for r in rows if not _ok(r, w, mode)]
        if not bad:
            W = dict(zip(names, w))
            if verbose:
                print("  potential verified exactly on all %d steps: Phi = %s" %
                      (len(steps), fmt(Lin(W), names)))
            return W, None
        sub += bad[:max_rows]


def _ok(row, w, mode):
    kind_, k, vec = row
    v = sum(a * b for a, b in zip(w, vec))
    if kind_ == "state":
        return v >= 0
    s, r = SENSE[mode[k]]
    return v <= r if s == "<=" else (v >= r if s == ">=" else v == r)


def _dual_cycle(rows, mode, names, deltas, states, verbose):
    """Farkas certificate that no weights exist: y >= 0 on the rows with sum y_t a_t = 0 and sum y_t r_t < 0,
    where each row is written as w.a_t <= r_t. Found by LP (smallest total weight), then checked exactly."""
    from scipy.optimize import linprog
    A, r, src = [], [], []
    for row in rows:
        kind_, k, vec = row
        if kind_ == "state":
            A.append([-v for v in vec]); r.append(0); src.append(row)
            continue
        s, rr = SENSE[mode[k]]
        if s in ("<=", "=="):
            A.append(list(vec)); r.append(rr); src.append(row)
        if s in (">=", "=="):
            A.append([-v for v in vec]); r.append(-rr); src.append(row)
    n = len(A)
    Aeq = np.array(A, dtype=float).T
    scale = np.maximum(1.0, np.abs(Aeq).max(axis=1, keepdims=True))
    res = linprog(np.ones(n), A_ub=np.array([r], dtype=float), b_ub=[-1.0], A_eq=Aeq / scale,
                  b_eq=np.zeros(len(names)), bounds=[(0, None)] * n, method="highs")
    if res.status != 0:
        if verbose:
            print("  no potential within the weight bounds (no exact cycle certificate: the bound is what fails)")
        return None
    supp = [i for i in range(n) if res.x[i] > 1e-9]
    # exact re-check on the support
    from .exact import feasible_nonneg
    Ex = [[A[i][j] for i in supp] for j in range(len(names))] + [[r[i] for i in supp]]
    # sum y a = 0 and sum y r = -1 exactly
    y = feasible_nonneg(Ex, [0] * len(names) + [-1])
    cert = []
    if y is not None:
        for i, yi in zip(supp, y):
            if yi:
                cert.append((yi, src[i]))
    if verbose:
        print("  no potential. Farkas certificate (%s): these steps, with these multiplicities, have total"
              % ("checked exactly" if y is not None else "LP only, exact check failed"))
        print("  change 0 in every feature, so no weights can make all of them go the asked way:")
        for yi, (kind_, k, vec) in sorted(cert, key=lambda t: -t[0])[:20]:
            ex = deltas.get((k, vec)) if kind_ == "step" else states.get(vec)
            print("    %s x  %s %s  (e.g. step %s)" % (yi, k, dict(zip(names, vec)), ex))
    return {"certificate": cert}


def _explain_potential(P, steps, deltas, names, verbose):
    out = P.explain(weight=lambda t: 0.0 if t == "abs" else 1.0)
    if out is None:
        return None
    tot, viol, duals = out
    ds = sorted(((t, d) for t, d in duals.items() if t != "abs"), key=lambda kv: -kv[1])
    if verbose:
        print("  no potential. Elastic LP: total violation %.4g. The conflict, as a weighted set of step changes"
              % tot)
        print("  (a non-negative combination of them that no weights can make decrease):")
        for t, d in ds[:15]:
            if isinstance(t, tuple):
                k, vec = t
                print("    %.4g x  %s %s  (e.g. step %d)" % (d, k, dict(zip(names, vec)), deltas[(k, vec)]))
            else:
                print("    %.4g x  %s" % (d, t))
    return {"violation": tot, "violated": viol, "weights": ds}


def separate(points, names, bad_cons=(), bad_points=(), bound=1000, integer=True, verbose=True,
             max_rows=4000):
    """a.x + c >= 0 at every point, <= -1 on the bad polyhedron (list of constraint strings) and at every bad
    point. Returns (a dict, c) or None."""
    pts = list({_vec(p, names) for p in points})
    bps = list({_vec(p, names) for p in bad_points})
    random.seed(2)
    sub = pts if len(pts) <= max_rows else random.sample(pts, max_rows)
    cons = [parse_cons(c, names) for c in bad_cons]
    brows = [e for c in cons for e in c.rows()]
    while True:
        P = LP()
        for n in names:
            P.unknown("a:" + n, -bound, bound, integer=integer)
            P.unknown("t:" + n, 0, bound)
            P.add({"t:" + n: 1, "a:" + n: -1}, ">=", 0, tag="abs")
            P.add({"t:" + n: 1, "a:" + n: 1}, ">=", 0, tag="abs")
        P.unknown("c", -bound * 10**6, bound * 10**6, integer=integer)
        for p in sub:
            co = {"a:" + n: v for n, v in zip(names, p) if v}
            co["c"] = 1
            P.add(co, ">=", 0, tag="point")
        for p in bps:
            co = {"a:" + n: v for n, v in zip(names, p) if v}
            co["c"] = 1
            P.add(co, "<=", -1, tag="bad point")
        if brows:  # Farkas: -a.x - c - 1 >= 0 follows from brows
            mus = []
            for j, e in enumerate(brows):
                P.nonneg("mu%d" % j)
                mus.append(("mu%d" % j, e))
            for n in names:
                co = {"a:" + n: -1}
                for m, e in mus:
                    if e[n]:
                        co[m] = co.get(m, 0) - float(e[n])
                P.add(co, "==", 0, tag="bad region")
            co = {"c": -1}
            for m, e in mus:
                if e[1]:
                    co[m] = co.get(m, 0) - float(e[1])
            P.add(co, ">=", 1, tag="bad region")
        sol = P.solve(minimize={"t:" + n: 1 for n in names})
        if sol is None:
            if verbose:
                print("  no separating inequality")
            return None
        a = [round(sol["a:" + n]) for n in names]
        c = round(sol["c"])
        badp = [p for p in pts if sum(x * y for x, y in zip(a, p)) + c < 0]
        if not badp:
            if brows:
                rows = [e for e in brows]
                e = Lin({n: v for n, v in zip(names, a)}) + c
                if R.implied(-e - 1, rows, names)[0] == "no":
                    if verbose:
                        print("  rounded inequality does not exclude the bad region")
                    return None
            if verbose:
                print("  separating inequality, exact on %d points: %s >= 0" %
                      (len(pts), fmt(Lin({n: v for n, v in zip(names, a)}) + c, names)))
            return dict(zip(names, a)), c
        sub += badp[:max_rows]


def fit_rules(steps, names, mod=1, track=(), residue_of=None, min_samples=3, guard="octagon", verbose=True):
    """Fit an affine map per kind (exact on every sample) and learn guards; returns (System, report).
    Kinds whose samples are not affine are split by the residues of tracked features (if mod > 1) and fitted
    per class; what still does not fit is reported and left out. residue_of: optional function(before) ->
    residue tuple, defaults to the tracked features mod `mod`."""
    groups = {}
    for k, a, b in steps:
        va, vb = _vec(a, names), _vec(b, names)
        res = tuple(va[names.index(t)] % mod for t in track) if mod > 1 else ()
        groups.setdefault((k, res), set()).add((va, vb))
    S = R.System(names, mod=mod, track=list(track), controls=["q"])
    report = {}
    for (k, res), pairs in sorted(groups.items(), key=lambda kv: str(kv[0])):
        pairs = sorted(pairs)
        if len(pairs) < min_samples:
            report[(k, res)] = "only %d samples" % len(pairs)
            continue
        X = np.array([list(a) + [1] for a, _ in pairs], dtype=float)
        Y = np.array([list(b) for _, b in pairs], dtype=float)
        sol, *_ = np.linalg.lstsq(X, Y, rcond=None)
        upd = {}
        okall = True
        for j, n in enumerate(names):
            coef = rationalize(sol[:, j], 64)
            e = Lin({m: coef[i] for i, m in enumerate(names)}) + coef[-1]
            if any(e.value(dict(zip(names, a))) != b[j] for a, b in pairs):
                okall = False
                break
            if e != Lin.var(n) and fmt(e) != n:
                upd[n] = e
        if not okall:
            report[(k, res)] = "not affine on %d samples" % len(pairs)
            continue
        gs = _learn_guard(pairs, names, guard)
        nm = "%s%s" % (k, "" if not res else "_r" + "".join(map(str, res)))
        S.rule(nm, guard=gs, update=upd, when=(lambda env, res=res: tuple(env[t] for t in track) == res)
               if res else None)
        report[(k, res)] = "affine (%d samples): %s" % (len(pairs), ", ".join(
            "%s' = %s" % (v, fmt(e, names)) for v, e in upd.items()) or "identity")
    if verbose:
        for kk, v in report.items():
            print("  %-24s %s" % ("%s%s" % kk, v))
    return S, report


def _learn_guard(pairs, names, how):
    xs = np.array([a for a, _ in pairs])
    out = []
    for i, n in enumerate(names):
        lo, hi = int(xs[:, i].min()), int(xs[:, i].max())
        out.append(Lin.var(n) >= lo)
        if hi - lo < 4:  # a small observed range is taken as exact; large ones are left open above
            out.append(Lin.var(n) <= hi)
    if how == "octagon":
        for i in range(len(names)):
            for j in range(len(names)):
                if i != j:
                    d = xs[:, i] - xs[:, j]
                    out.append(Lin.var(names[i]) - Lin.var(names[j]) >= int(d.min()))
    return out


def lex_ranking(steps, names, max_levels=8, bound=1000, verbose=True):
    """Lexicographic linear ranking from a trace: weights w1, w2, ... such that every step leaves the tuple
    (w1.x, w2.x, ...) lexicographically smaller (each level: never increases on the steps that remain, and
    drops by >= 1 on as many of them as possible; those are removed before the next level). Returns
    (levels, leftover distinct changes). Checked exactly on every step. An empty leftover means every
    recorded step decreases the tuple: evidence that the phase ends, and the measure to prove it with."""
    from scipy.optimize import linprog
    rows = sorted({tuple(int(b.get(n, 0)) - int(a.get(n, 0)) for n in names) for _, a, b in steps})
    rows = [d for d in rows]
    levels = []
    while rows and len(levels) < max_levels:
        m, k = len(rows), len(names)
        # variables: w (k, free in [-bound, bound]), t (m, in [0,1]); w.d + t <= 0; maximise sum t
        c = np.concatenate([np.zeros(k), -np.ones(m)])
        from scipy.sparse import hstack, csr_matrix, identity
        A = hstack([csr_matrix(np.array(rows, dtype=float)), identity(m, format="csr")]).tocsr()
        res = linprog(c, A_ub=A, b_ub=np.zeros(m), bounds=[(-bound, bound)] * k + [(0, 1)] * m, method="highs")
        if res.status != 0:
            break
        w = integerize(rationalize(res.x[:k]))
        if not any(w):
            break
        dots = [sum(a * b for a, b in zip(w, d)) for d in rows]
        if any(v > 0 for v in dots):  # rounding broke it: stop rather than report something unchecked
            break
        strict = [d for d, v in zip(rows, dots) if v < 0]
        if not strict:
            break
        levels.append(dict(zip(names, w)))
        if verbose:
            print("  level %d: %s  (drops on %d of %d remaining distinct changes)" %
                  (len(levels), fmt(Lin(dict(zip(names, w))), names), len(strict), len(rows)))
        rows = [d for d, v in zip(rows, dots) if v == 0]
    if verbose:
        print("  %d distinct changes left that no level decreases%s" %
              (len(rows), (": e.g. " + str(dict(zip(names, rows[0])))) if rows else ""))
    return levels, rows
