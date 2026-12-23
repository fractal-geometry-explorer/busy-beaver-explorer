"""Inductive linear budgets for guarded affine rule systems (Farkas + LP), checked exactly.

A *system* has integer state variables, a finite control (named states) and rules

    rule name:  src control, guard (linear constraints over variables and fresh inputs),
                update (new value of each variable as an affine expression), dst control,
                optional residue condition when(r) on the variables' residues mod N.

Variables listed in `track` are split by their residue mod N, so a *location* is (control, residues). A
*budget* is one linear form per location,

    B_loc(x) = sum_v a_v * x_v + c_key(loc)  >= 0,

with slopes a shared by all locations and an offset c that may depend on the location (PR 158's residue credit
phi(z mod 3, H mod 3) is such an offset). `synthesize` finds a, c by LP such that

  * every rule keeps it:  guard(x, u) and facts(x) and B_src(x) >= 0  ==>  B_dst(x') >= 0,
  * the bad regions violate it (B <= -1 there), and the given start points satisfy it;

using the affine Farkas lemma with a fixed multiplier lambda on B_src (1 by default, or 0/1 chosen per rule by
MILP), then rounds to integers and re-checks *everything* exactly (`verify`), with fresh Farkas multipliers
found by an exact rational simplex. Integer variables are relaxed to rationals, which is sound (a real
implication holds in particular for integers). When no budget exists, `explain` runs the LP elastically and
reports which rule instances conflict, with their Farkas weights: the counterexample shape.

`ranking` finds a linear ranking function (each listed rule decreases it by >= 1 and it stays >= 0), the
termination half of a phase lemma. `lean` writes one Lean lemma per (rule instance, inequality), closed by omega.
"""
import itertools
from fractions import Fraction

from .lin import Lin, Cons, ONE, parse, parse_cons, fmt
from .lp import LP
from .exact import feasible_nonneg, integerize, rationalize


class Rule:
    def __init__(self, name, src, dst, guard, update, inputs, when):
        self.name, self.src, self.dst = name, src, dst
        self.guard, self.update, self.inputs, self.when = guard, update, inputs, when


class Inst:
    """A rule applied at one source location (residues fixed)."""

    def __init__(self, rule, src, dst, res):
        self.rule, self.src, self.dst, self.res = rule, src, dst, res

    @property
    def tag(self):
        return "%s@%s" % (self.rule.name, loc_str(self.src))


def loc_str(loc):
    q, r = loc
    return q if not r else "%s[%s]" % (q, ",".join(map(str, r)))


class System:
    def __init__(self, vars, mod=1, track=(), controls=("q",)):
        self.vars = list(vars)
        self.N = mod
        self.track = list(track)
        for t in self.track:
            assert t in self.vars, t
        self.controls = list(controls)
        self.rules = []
        self.facts = []  # (name, Cons, control or None, assume)

    # ---- building -----------------------------------------------------------------------------------------
    def rule(self, name, guard=(), update=None, inputs=(), when=None, src=None, dst=None):
        names = self.vars + list(inputs)
        g = [parse_cons(c, names) for c in guard]
        up = {v: parse(e, names) for v, e in (update or {}).items()}
        for v in up:
            assert v in self.vars, "update of unknown variable %r" % v
        src = src or self.controls[0]
        self.rules.append(Rule(name, src, dst or src, g, up, list(inputs), when))
        return self

    def fact(self, cons, name=None, control=None, assume=False):
        """A linear fact assumed at every location (of `control`). Unless assume=True, verify() also checks
        that every rule keeps it (so it is a proved invariant, not an assumption)."""
        c = parse_cons(cons, self.vars)
        self.facts.append((name or str(cons), c, control, assume))
        return self

    # ---- locations ----------------------------------------------------------------------------------------
    def residues(self):
        return list(itertools.product(range(self.N), repeat=len(self.track))) if self.track else [()]

    def locations(self):
        return [(q, r) for q in self.controls for r in self.residues()]

    def _resmod(self, e, env, what):
        """e mod N from the residues in env (tracked names); None if e depends on an untracked name."""
        N = self.N
        s = e[ONE]
        for k in e.vars():
            c = e[k]
            if c.denominator != 1:
                raise ValueError("%s: non-integer coefficient %s" % (what, c))
            if k in env:
                s += c * env[k]
            elif c % N != 0:
                return None
        if s.denominator != 1:
            raise ValueError("%s: non-integer constant" % what)
        return int(s) % N

    def instances(self):
        out = []
        N = self.N
        for r in self.rules:
            tin = [u for u in r.inputs] if N > 1 else []
            for res in self.residues():
                for ires in (itertools.product(range(N), repeat=len(tin)) if tin else [()]):
                    env = dict(zip(self.track, res))
                    env.update(zip(tin, ires))
                    if r.when is not None and not r.when(env):
                        continue
                    ok = True
                    for c in r.guard:  # drop residue-inconsistent copies of equality guards
                        if c.sense == "==" and N > 1:
                            m = self._resmod(c.e, env, r.name)
                            if m is not None and m != 0:
                                ok = False
                    if not ok:
                        continue
                    new = []
                    for v in self.track:
                        e = r.update.get(v, Lin.var(v))
                        m = self._resmod(e, env, "%s: update of %s" % (r.name, v))
                        if m is None:
                            raise ValueError("rule %s: residue of %s' is not determined; track the variables "
                                             "it depends on, or give the input a residue" % (r.name, v))
                        new.append(m)
                    inst = Inst(r, (r.src, res), (r.dst, tuple(new)), env)
                    out.append(inst)
        return out

    def fact_rows(self, loc, include_assumed=True):
        rows = []
        for name, c, ctl, assume in self.facts:
            if ctl is not None and ctl != loc[0]:
                continue
            if not include_assumed and assume:
                continue
            rows += [(name, e) for e in c.rows()]
        return rows


# ---- budgets ------------------------------------------------------------------------------------------------
class Budget:
    """B_loc(x) = a.x + c[key(loc)]."""

    def __init__(self, system, a, c, key, name="B"):
        self.S, self.a, self.c, self.key, self.name = system, a, c, key, name

    def at(self, loc):
        e = Lin.const(self.c.get(self.key(loc), 0))
        for v, x in self.a.items():
            e = e + Lin.var(v) * x
        return e

    def __str__(self):
        slope = fmt(Lin({v: x for v, x in self.a.items()}), self.S.vars)
        lines = ["%s(x) = %s + c(loc) >= 0" % (self.name, slope)]
        offs = {}
        for loc in self.S.locations():
            offs.setdefault(self.key(loc), []).append(loc)
        for k in sorted(offs, key=str):
            lines.append("  c%s = %s" % (k if isinstance(k, tuple) else "(%s)" % (k,), self.c.get(k, 0)))
        return "\n".join(lines)


def key_location(loc):
    return loc


def key_by(*names, system=None):
    """Offset depends only on the control and the residues of the named tracked variables."""
    def k(loc):
        q, r = loc
        env = dict(zip(system.track, r))
        return (q,) + tuple(env[n] for n in names)
    return k


def _bad_instances(S, bad):
    out = []
    for item in bad:
        ctl, when, cons = item
        cons = [parse_cons(c, S.vars) for c in cons]
        for loc in S.locations():
            if ctl is not None and loc[0] != ctl:
                continue
            env = dict(zip(S.track, loc[1]))
            if when is not None and not when(env):
                continue
            out.append((loc, cons))
    return out


def synthesize(S, bad=(), init=(), key=None, fix=None, bound=64, cbound=10**6, lam="auto",
               integer=True, hyps=(), objective="l1", verbose=True, time_limit=600, tight=0.0,
               allow_empty=False):
    """Find a budget (see module doc). Returns a verified Budget, or None (then call explain with the same
    arguments). `init`: list of (loc, {var: value}). `fix`: {var: value} pins slopes (normalisation).
    `hyps`: earlier verified Budgets, used as extra hypotheses (strengthening).
    `allow_empty`: accept a budget that is unsatisfiable at some locations (it then says that the run from
    `init` never visits them); only meaningful with start points."""
    key = key or key_location
    modes = [1] if lam == 1 else ([0, 1] if lam == "01" else None)
    if lam == "auto":
        b = synthesize(S, bad, init, key, fix, bound, cbound, 1, integer, hyps, objective, verbose, time_limit, tight,
                       allow_empty)
        if b is not None:
            return b
        if verbose:
            print("  lambda = 1 everywhere fails; trying lambda in {0,1} per rule")
        return synthesize(S, bad, init, key, fix, bound, cbound, "01", integer, hyps, objective, verbose,
                          time_limit, tight, allow_empty)
    P, meta = _build(S, bad, init, key, fix, bound, cbound, modes, integer, hyps, objective)
    obj = dict(meta["obj"])
    if tight:  # prefer the smallest offsets (the tightest budget the start points allow)
        for k in meta["keys"]:
            obj["c:%s" % (k,)] = tight
    sol = P.solve(minimize=obj, time_limit=time_limit)
    if sol is None:
        if verbose:
            print("  no budget (LP infeasible); use explain() for the conflict")
        return None
    a = {v: sol["a:" + v] for v in S.vars}
    keys = meta["keys"]
    c = {k: sol["c:%s" % (k,)] for k in keys}
    vec = integerize(rationalize([a[v] for v in S.vars] + [c[k] for k in keys]))
    B = Budget(S, {v: Fraction(vec[i]) for i, v in enumerate(S.vars)},
               {k: Fraction(vec[len(S.vars) + j]) for j, k in enumerate(keys)}, key)
    ok, rep = verify(S, [B] + list(hyps), bad=bad, init=init, quiet=True, allow_empty=allow_empty)
    if not ok:
        # rounding hurt: retry exact verification with plain rationals (no integer scaling)
        if verbose:
            print("  rounded budget failed the exact check:", rep[:3])
        return None
    if verbose:
        print("  budget found and verified exactly (%d rule instances)" % len(S.instances()))
    return B


def _build(S, bad, init, key, fix, bound, cbound, modes, integer, hyps, objective, elastic=False):
    P = LP()
    keys = []
    for loc in S.locations():
        k = key(loc)
        if k not in keys:
            keys.append(k)
    for v in S.vars:
        lo, hi = -bound, bound
        if fix and v in fix:
            lo = hi = fix[v]
        P.unknown("a:" + v, lo, hi, integer=integer)
        P.unknown("t:" + v, 0, bound)
        P.add({"t:" + v: 1, "a:" + v: -1}, ">=", 0, tag="abs")
        P.add({"t:" + v: 1, "a:" + v: 1}, ">=", 0, tag="abs")
    for k in keys:
        P.unknown("c:%s" % (k,), -cbound, cbound, integer=integer)
    obj = {"t:" + v: 1 for v in S.vars}
    cnt = itertools.count()

    def hyp_rows(loc, inst_guard):
        rows = [("guard", e) for c in inst_guard for e in c.rows()]
        rows += S.fact_rows(loc)
        for H in hyps:
            rows.append((H.name, H.at(loc)))
        return rows

    def farkas(tag, target_coef, target_const, varnames, rows, lam_src_loc=None, lam_mode=None):
        """Add: target (LP-linear coefficients per variable + constant) is implied by rows (>= 0, constants),
        plus lam * B_src when lam_src_loc is given."""
        mus = []
        for (_, e) in rows:
            m = "m%d" % next(cnt)
            P.nonneg(m)
            mus.append((m, e))
        lamv = None
        if lam_src_loc is not None and lam_mode is None:
            lamv = "lam%d" % next(cnt)
            P.unknown(lamv, 0, 1, integer=True)
        for w in varnames:
            co = dict(target_coef.get(w, {}))
            for m, e in mus:
                if e[w] != 0:
                    co[m] = co.get(m, 0) - float(e[w])
            if lam_src_loc is not None and w in S.vars:
                if lam_mode is not None:
                    if lam_mode:
                        co["a:" + w] = co.get("a:" + w, 0) - lam_mode
                else:  # p = lam * a_w, linearised
                    p = "p%d" % next(cnt)
                    P.unknown(p, -bound, bound)
                    _prod(P, p, lamv, "a:" + w, bound, tag)
                    co[p] = co.get(p, 0) - 1
            P.add(co, "==", 0, tag=tag)
        co = dict(target_const)
        for m, e in mus:
            if e[ONE] != 0:
                co[m] = co.get(m, 0) - float(e[ONE])
        if lam_src_loc is not None:
            ck = "c:%s" % (key(lam_src_loc),)
            if lam_mode is not None:
                if lam_mode:
                    co[ck] = co.get(ck, 0) - lam_mode
            else:
                p = "p%d" % next(cnt)
                P.unknown(p, -cbound, cbound)
                _prod(P, p, lamv, ck, cbound, tag)
                co[p] = co.get(p, 0) - 1
        P.add(co, ">=", 0, tag=tag)

    # rules
    for inst in S.instances():
        r = inst.rule
        varnames = S.vars + r.inputs
        # B_dst(x') coefficients: sum_v a_v * upd_v[w]
        tc = {}
        tconst = {"c:%s" % (key(inst.dst),): 1}
        for v in S.vars:
            u = r.update.get(v, Lin.var(v))
            for w in u.vars():
                tc.setdefault(w, {})
                tc[w]["a:" + v] = tc[w].get("a:" + v, 0) + float(u[w])
            if u[ONE] != 0:
                tconst["a:" + v] = tconst.get("a:" + v, 0) + float(u[ONE])
        for lm in modes or [None]:
            pass
        lam_mode = modes[0] if modes and len(modes) == 1 else None
        farkas(inst.tag, tc, tconst, varnames, hyp_rows(inst.src, r.guard), lam_src_loc=inst.src,
               lam_mode=lam_mode)
    # bad regions: -B(x) - 1 >= 0 follows from the region's rows and the facts
    for loc, cons in _bad_instances(S, bad):
        tc = {v: {"a:" + v: -1} for v in S.vars}
        tconst = {"c:%s" % (key(loc),): -1}
        rows = [("bad", e) for c in cons for e in c.rows()] + S.fact_rows(loc)
        rows += [(H.name, H.at(loc)) for H in hyps]
        farkas("bad@%s" % loc_str(loc), tc, dict(tconst, **{}), S.vars, rows)
        # constant -1: move into a row tweak
        P.rows[-1] = (dict(P.rows[-1][0]), ">=", 1.0, P.rows[-1][3])
    # start points
    for loc, pt in init:
        co = {"c:%s" % (key(loc),): 1}
        for v in S.vars:
            if pt.get(v, 0):
                co["a:" + v] = co.get("a:" + v, 0) + float(pt[v])
        P.add(co, ">=", 0, tag="init@%s" % loc_str(loc))
    return P, {"obj": obj, "keys": keys}


def _prod(P, p, lam, x, B, tag):
    """p = lam * x for binary lam and |x| <= B (big-M)."""
    P.add({p: 1, x: -1, lam: -B}, ">=", -B, tag=tag)   # p >= x - B(1-lam)
    P.add({p: 1, x: -1, lam: B}, "<=", B, tag=tag)     # p <= x + B(1-lam)
    P.add({p: 1, lam: -B}, "<=", 0, tag=tag)           # p <= B lam
    P.add({p: 1, lam: B}, ">=", 0, tag=tag)            # p >= -B lam


def explain(S, bad=(), init=(), key=None, fix=None, bound=64, cbound=10**6, lam=1, hyps=(), top=20):
    """Why no budget: the elastic LP (lambda fixed to 1, continuous). Prints and returns the conflicting rule
    instances with their violations and Farkas weights."""
    key = key or key_location
    P, meta = _build(S, bad, init, key, fix, bound, cbound, [lam], False, hyps, "l1")
    out = P.explain(weight=lambda t: 0.0 if t == "abs" else 1.0, top=top)
    if out is None:
        print("  elastic LP failed")
        return None
    tot, viol, duals = out
    print("  minimal total violation %.4g" % tot)
    for t, s in viol:
        print("    violated: %-40s by %.4g" % (t, s))
    ds = sorted(((t, d) for t, d in duals.items() if t != "abs"), key=lambda kv: -kv[1])[:top]
    print("  Farkas weights of the conflict (largest first):")
    for t, d in ds:
        print("    %-40s %.4g" % (t, d))
    return tot, viol, ds


# ---- exact verification -------------------------------------------------------------------------------------
def implied(target, rows, names):
    """Exact affine Farkas: is target >= 0 implied by rows (each >= 0) over the rationals? Returns
    ('yes', multipliers) / ('vacuous', multipliers) / ('no', None)."""
    m = len(rows)
    A, b = [], []
    for w in names:
        A.append([float(0) if e[w] == 0 else e[w] for e in rows] + [0])
        b.append(target[w])
    A.append([e[ONE] for e in rows] + [1])  # sum y e[1] + nu = target[1]
    b.append(target[ONE])
    y = feasible_nonneg(A, b) if rows or True else None
    if y is not None:
        return "yes", y[:m]
    A2 = [row[:] for row in A[:-1]]
    b2 = [0] * len(names)
    A2.append(A[-1])
    b2.append(-1)
    y = feasible_nonneg(A2, b2)
    if y is not None:
        return "vacuous", y[:m]
    return "no", None


def verify(S, budgets, bad=(), init=(), quiet=False, allow_empty=False):
    """Exact check that the conjunction of `budgets` and the system's facts is inductive, excludes `bad`, and
    holds at `init`. Returns (ok, failures). Unless `allow_empty`, it also fails when the budgets are
    unsatisfiable at some location."""
    fails = []
    n = 0
    for inst in S.instances():
        r = inst.rule
        names = S.vars + r.inputs
        rows = [e for c in r.guard for e in c.rows()] + [e for _, e in S.fact_rows(inst.src)]
        rows += [B.at(inst.src) for B in budgets]
        sub = {v: r.update.get(v, Lin.var(v)) for v in S.vars}
        targets = [(B.name, B.at(inst.dst)) for B in budgets]
        targets += [(nm, e) for nm, e in S.fact_rows(inst.dst, include_assumed=False)]
        for nm, t in targets:
            n += 1
            st, _ = implied(t.subst(sub), rows, names)
            if st == "no":
                fails.append("%s does not keep %s" % (inst.tag, nm))
    for loc, cons in _bad_instances(S, bad):
        rows = [e for c in cons for e in c.rows()] + [e for _, e in S.fact_rows(loc)]
        rows += [B.at(loc) for B in budgets]
        st, _ = implied(Lin.const(-1), rows, S.vars)
        n += 1
        if st == "no":
            fails.append("bad region at %s not excluded" % loc_str(loc))
    for loc, pt in init:
        for B in budgets:
            n += 1
            if B.at(loc).value({v: pt.get(v, 0) for v in S.vars}) < 0:
                fails.append("init %s violates %s" % (loc_str(loc), B.name))
        for nm, e in S.fact_rows(loc):
            if e.value({v: pt.get(v, 0) for v in S.vars}) < 0:
                fails.append("init %s violates fact %s" % (loc_str(loc), nm))
    for loc in ([] if allow_empty else S.locations()):  # non-vacuity: the budgets and facts must leave some point
        rows = [e for _, e in S.fact_rows(loc)] + [B.at(loc) for B in budgets]
        if implied(Lin.const(-1), rows, S.vars)[0] != "no":
            fails.append("vacuous at %s: budgets and facts are contradictory there" % loc_str(loc))
    if not quiet:
        print("  exact check: %d implications, %d failures" % (n, len(fails)))
        for f in fails[:20]:
            print("    " + f)
    return not fails, fails


# ---- ranking functions --------------------------------------------------------------------------------------
def ranking(S, rules=None, key=None, hyps=(), bound=64, cbound=10**6, verbose=True):
    """Linear ranking function R_loc(x) = b.x + d(loc): for every instance of the listed rules (default all),
    guard & facts & hyps imply R_src(x) >= 0 and R_src(x) - R_dst(x') >= 1. Verified exactly."""
    key = key or key_location
    P = LP()
    keys = []
    for loc in S.locations():
        k = key(loc)
        if k not in keys:
            keys.append(k)
    for v in S.vars:
        P.unknown("a:" + v, -bound, bound, integer=True)
        P.unknown("t:" + v, 0, bound)
        P.add({"t:" + v: 1, "a:" + v: -1}, ">=", 0)
        P.add({"t:" + v: 1, "a:" + v: 1}, ">=", 0)
    for k in keys:
        P.unknown("c:%s" % (k,), -cbound, cbound, integer=True)
    cnt = itertools.count()
    insts = [i for i in S.instances() if rules is None or i.rule.name in rules]

    def imp(tag, coef, const, names, rows, rhs):
        mus = []
        for e in rows:
            m = "m%d" % next(cnt)
            P.nonneg(m)
            mus.append((m, e))
        for w in names:
            co = dict(coef.get(w, {}))
            for m, e in mus:
                if e[w] != 0:
                    co[m] = co.get(m, 0) - float(e[w])
            P.add(co, "==", 0, tag=tag)
        co = dict(const)
        for m, e in mus:
            if e[ONE] != 0:
                co[m] = co.get(m, 0) - float(e[ONE])
        P.add(co, ">=", rhs, tag=tag)

    for inst in insts:
        r = inst.rule
        names = S.vars + r.inputs
        rows = [e for c in r.guard for e in c.rows()] + [e for _, e in S.fact_rows(inst.src)]
        rows += [H.at(inst.src) for H in hyps]
        # R_src(x) >= 0
        imp(inst.tag + ":nonneg", {v: {"a:" + v: 1} for v in S.vars}, {"c:%s" % (key(inst.src),): 1},
            names, rows, 0)
        # R_src(x) - R_dst(x') >= 1
        coef = {v: {"a:" + v: 1} for v in S.vars}
        const = {"c:%s" % (key(inst.src),): 1}
        ck = "c:%s" % (key(inst.dst),)
        const[ck] = const.get(ck, 0) - 1
        for v in S.vars:
            u = r.update.get(v, Lin.var(v))
            for w in u.vars():
                coef.setdefault(w, {})
                coef[w]["a:" + v] = coef[w].get("a:" + v, 0) - float(u[w])
            if u[ONE] != 0:
                const["a:" + v] = const.get("a:" + v, 0) - float(u[ONE])
        imp(inst.tag + ":dec", coef, const, names, rows, 1)
    obj = {"t:" + v: 1 for v in S.vars}
    obj.update({"c:%s" % (k,): 1e-3 for k in keys})
    sol = P.solve(minimize=obj)
    if sol is None:
        if verbose:
            print("  no linear ranking function")
        return None
    vec = [round(sol["a:" + v]) for v in S.vars] + [round(sol["c:%s" % (k,)]) for k in keys]
    R = Budget(S, {v: Fraction(vec[i]) for i, v in enumerate(S.vars)},
               {k: Fraction(vec[len(S.vars) + j]) for j, k in enumerate(keys)}, key, name="R")
    # exact check
    bad = []
    for inst in insts:
        r = inst.rule
        names = S.vars + r.inputs
        rows = [e for c in r.guard for e in c.rows()] + [e for _, e in S.fact_rows(inst.src)]
        rows += [H.at(inst.src) for H in hyps]
        sub = {v: r.update.get(v, Lin.var(v)) for v in S.vars}
        if implied(R.at(inst.src), rows, names)[0] == "no":
            bad.append(inst.tag + ": R < 0 possible")
        if implied(R.at(inst.src) - R.at(inst.dst).subst(sub) - 1, rows, names)[0] == "no":
            bad.append(inst.tag + ": no decrease")
    if bad:
        if verbose:
            print("  ranking function failed the exact check:", bad[:5])
        return None
    if verbose:
        print("  ranking function verified exactly (%d instances)" % len(insts))
    return R


# ---- Lean export --------------------------------------------------------------------------------------------
def lean(S, budgets, namespace="BudgetLP", bad=()):
    """Lean 4 source: one lemma per (rule instance, budget), stated over Int with the residue hypotheses,
    closed by omega. Facts not marked assume are included as hypotheses and as goals."""
    def L(e):
        s = fmt(e, S.vars)
        return s.replace("*", " * ")

    out = ["-- generated by tools/py/budgetlp (rules.lean); every lemma is closed by omega", "",
           "set_option linter.unusedVariables false", "", "namespace %s" % namespace, ""]
    idx = 0
    for inst in S.instances():
        r = inst.rule
        names = S.vars + r.inputs
        hs = []
        for v, x in inst.res.items():
            hs.append("%s %% %d = %d" % (v, S.N, x))
        hs += ["%s >= 0" % L(e) for c in r.guard for e in ([c.e] if c.sense == ">=" else [])]
        hs += ["%s = 0" % L(c.e) for c in r.guard if c.sense == "=="]
        hs += ["%s >= 0" % L(e) for _, e in S.fact_rows(inst.src)]
        hs += ["%s >= 0" % L(B.at(inst.src)) for B in budgets]
        sub = {v: r.update.get(v, Lin.var(v)) for v in S.vars}
        goals = [B.at(inst.dst).subst(sub) for B in budgets]
        goals += [e.subst(sub) for _, e in S.fact_rows(inst.dst, include_assumed=False)]
        for gi, g in enumerate(goals):
            idx += 1
            nm = "keep_%s_%d" % ("".join(ch if ch.isalnum() else "_" for ch in r.name), idx)
            binders = " ".join(names)
            hyp = "".join("\n    (h%d : %s)" % (i, h) for i, h in enumerate(hs))
            out.append("theorem %s (%s : Int)%s :\n    %s >= 0 := by omega\n" % (nm, binders, hyp, L(g)))
    out.append("end %s" % namespace)
    return "\n".join(out) + "\n"
