"""The fixpoint engine: template polyhedra with residue classes, seeded by runs, weakened by counterexamples.

An invariant has, at each control location,

  * residue atoms   e mod m in R        for each residue term (e, m), R a set of residues (all of Z_m = no claim);
  * a class split   key = the residues of the chosen `key` terms; a class that is never reached is excluded;
  * per reached class, linear atoms   d.x + c >= 0   for each direction d (c = None: no claim).

`Engine.fixpoint()` starts from the tightest such invariant that holds on the given sample points and repeats:
ask Z3 for a transition  I(src) and guard and not I(dst)(x')  (a counterexample to induction); weaken the atoms
of I(dst) that x' violates. A violated linear atom is moved to the exact bound of that transition (Z3 Optimize:
the minimum of d.x' over I(src) and the guard), or dropped if there is none or if it has moved more than `widen`
times. Every step only weakens, so it ends, and the result is inductive and contains the samples and the
start. `check()` then re-states the result as plain formulas and re-checks start, every transition and the bad
regions with fresh solvers (it shares no state with the search).
"""
import itertools
import time

import z3


def dot(d, pt):
    return sum(c * pt[v] for v, c in d.items())


def dir_str(d, c=None):
    parts = []
    for v, k in d.items():
        s = "-" if k < 0 else "+"
        parts.append((s, v if abs(k) == 1 else "%d*%s" % (abs(k), v)))
    if c:
        parts.append(("-" if c < 0 else "+", str(abs(c))))
    out = ""
    for i, (s, t) in enumerate(parts):
        out += (("-" if s == "-" else "") + t) if i == 0 else " %s %s" % (s, t)
    return out or "0"


def norm_dir(d):
    return tuple(sorted((v, int(c)) for v, c in d.items() if c))


def key_val(it, x):
    if it[1] == "cap":
        return -1 if x < 0 else min(x, it[2])
    return x % it[1]


def key_cond(it, r, term):
    if it[1] == "cap":
        return term <= -1 if r < 0 else (term >= r if r == it[2] else term == r)
    return term % it[1] == r


def key_str(it, r):
    e = dir_str(it[0])
    if it[1] == "cap":
        return "%s < 0" % e if r < 0 else ("%s >= %d" % (e, r) if r == it[2] else "%s = %d" % (e, r))
    return "%s mod %d = %d" % (e, it[1], r)


class Inv:
    """The invariant as data. res[loc][(ti)] = set of residues of residue term ti; cls[loc][key] = list of
    constants (one per direction, None = dropped)."""

    def __init__(self, P, dirs, rterms, key):
        self.P, self.dirs, self.rterms, self.key = P, dirs, rterms, key
        self.res = {l: [set() for _ in rterms] for l in P.locs}
        self.cls = {l: {} for l in P.locs}

    # A key item is (e, m) (the residue of e mod m) or (e, "cap", T) (the value of e if 0 <= e < T, else T for
    # "large" and -1 for "negative"): the second kind gives small values of a counter their own classes.
    def keyof(self, pt):
        return tuple(key_val(it, dot(it[0], pt)) for it in self.key)

    def key_z3(self, k, X):
        return [key_cond(it, r, z3.Sum([c * X[v] for v, c in it[0].items()])) for it, r in zip(self.key, k)]

    def holds(self, loc, pt):
        for (e, m), R in zip(self.rterms, self.res[loc]):
            if dot(e, pt) % m not in R:
                return False
        cs = self.cls[loc].get(self.keyof(pt))
        if cs is None:
            return False
        return all(c is None or dot(d, pt) + c >= 0 for d, c in zip(self.dirs, cs))

    def formula(self, loc, X):
        """Z3 formula over the terms X[var]."""
        def lin(e):
            return z3.Sum([c * X[v] for v, c in e.items()]) if e else z3.IntVal(0)
        f = []
        for (e, m), R in zip(self.rterms, self.res[loc]):
            if len(R) < m:
                f.append(z3.Or([lin(e) % m == r for r in sorted(R)]))
        alts = []
        for k, cs in sorted(self.cls[loc].items()):
            g = self.key_z3(k, X)
            g += [lin(d) + c >= 0 for d, c in zip(self.dirs, cs) if c is not None]
            alts.append(z3.And(g) if g else z3.BoolVal(True))
        f.append(z3.Or(alts) if alts else z3.BoolVal(False))
        return z3.And(f)

    def pretty(self, hide_trivial=True):
        out = []
        for l in self.P.locs:
            out.append("at %s:" % l)
            for (e, m), R in zip(self.rterms, self.res[l]):
                if len(R) < m:
                    out.append("  %s mod %d in {%s}" % (dir_str(e), m, ",".join(map(str, sorted(R)))))
            if not self.cls[l]:
                out.append("  unreachable")
            # atoms shared by all classes first
            shared = {}
            for i, d in enumerate(self.dirs):
                cs = [c[i] for c in self.cls[l].values()]
                if cs and all(c is not None for c in cs):
                    shared[i] = max(cs)
            for k, cs in sorted(self.cls[l].items()):
                head = ", ".join(key_str(it, r) for it, r in zip(self.key, k))
                atoms = ["%s >= 0" % dir_str(d, c) for d, c in zip(self.dirs, cs) if c is not None]
                out.append("  %s%s" % ((head + ":  ") if head else "", ",  ".join(atoms) or "(no bound)"))
        return "\n".join(out)

    def size(self):
        return sum(1 for l in self.P.locs for cs in self.cls[l].values() for c in cs if c is not None)


class Engine:
    def __init__(self, P, dirs, rterms=(), key=(), widen=6, opt_timeout=3000, verbose=False):
        self.P = P
        seen, ds = set(), []
        for d in dirs:
            n = norm_dir(d)
            if n and n not in seen:
                seen.add(n)
                ds.append(dict(n))
        self.inv = Inv(P, ds, list(rterms), list(key))
        self.widen, self.opt_timeout, self.verbose = widen, opt_timeout, verbose
        self.moves = {}          # (loc, key, i) -> number of weakenings
        self.ctis = []           # (transition name, src loc, src point, dst loc, dst point)
        self.queries = 0
        self.Xp = {v: z3.Int(v + "'") for v in P.vars}

    # ---- joins --------------------------------------------------------------------------------------------
    def join_point(self, loc, pt):
        I = self.inv
        for (e, m), R in zip(I.rterms, I.res[loc]):
            R.add(dot(e, pt) % m)
        k = I.keyof(pt)
        cs = I.cls[loc].get(k)
        if cs is None:
            I.cls[loc][k] = [-dot(d, pt) for d in I.dirs]
            return
        for i, d in enumerate(I.dirs):
            if cs[i] is not None and dot(d, pt) + cs[i] < 0:
                cs[i] = -dot(d, pt)

    def seed(self, samples):
        for loc, pt in samples:
            self.join_point(loc, pt)

    # ---- one transition -----------------------------------------------------------------------------------
    def _step_formula(self, t):
        P = self.P
        f = [t.guard] + P.assumed(t.src)
        f += [self.Xp[v] == t.update.get(v, P.X[v]) for v in P.vars]
        return f

    def _model_points(self, m, t):
        P = self.P
        src = {v: m.eval(P.X[v], model_completion=True).as_long() for v in P.vars}
        dst = {v: m.eval(self.Xp[v], model_completion=True).as_long() for v in P.vars}
        return src, dst

    def _weaken(self, t, src_f, step, pt):
        """Weaken I(t.dst) so that it contains pt, using exact one-step bounds where Z3 finds them."""
        I, loc = self.inv, t.dst
        for (e, m), R in zip(I.rterms, I.res[loc]):
            R.add(dot(e, pt) % m)
        k = I.keyof(pt)
        new = k not in I.cls[loc]
        if new:
            I.cls[loc][k] = [-dot(d, pt) for d in I.dirs]
        cs = I.cls[loc][k]
        keyc = I.key_z3(k, self.Xp)
        for i, d in enumerate(I.dirs):
            if cs[i] is None or (not new and dot(d, pt) + cs[i] >= 0):
                continue
            n = self.moves.get((loc, k, i), 0) + 1
            self.moves[(loc, k, i)] = n
            if n > self.widen:
                cs[i] = None
                continue
            o = z3.Optimize()
            o.set("timeout", self.opt_timeout)
            o.add(src_f, *step)
            o.add(*keyc)
            h = o.minimize(z3.Sum([c * self.Xp[v] for v, c in d.items()]))
            self.queries += 1
            r = o.check()
            lo = o.lower(h) if r == z3.sat else None
            if lo is not None and z3.is_int_value(lo):
                cs[i] = max(cs[i], -lo.as_long())
            elif r == z3.sat:
                cs[i] = None                       # unbounded below: no such atom
            else:
                cs[i] = max(cs[i], -dot(d, pt))    # no answer in time: at least cover the point

    def _push(self, t, src_f):
        """Weaken I(t.dst) until transition t keeps the invariant. Returns True if anything changed."""
        P, I = self.P, self.inv
        step = self._step_formula(t)
        changed = False
        while True:
            s = z3.Solver()
            s.add(src_f, *step)
            s.add(z3.Not(I.formula(t.dst, self.Xp)))
            self.queries += 1
            r = s.check()
            if r == z3.unsat:
                return changed
            if r != z3.sat:
                raise RuntimeError("Z3 gave no answer on transition %s" % t.name)
            src, dst = self._model_points(s.model(), t)
            self.ctis.append((t.name, t.src, src, t.dst, dst))
            self._weaken(t, src_f, step, dst)
            changed = True

    def fixpoint(self, max_rounds=200, deadline=None):
        P, I = self.P, self.inv
        from .prog import Tr
        starts = [Tr("start", None, loc, [], z3.And([cond] + P.assumed(loc)), {}) for loc, _pt, cond in P.inits]
        for rnd in range(max_rounds):
            changed = False
            for t in starts:
                changed |= self._push(t, z3.BoolVal(True))
            for t in P.trans:
                if not I.cls[t.src]:
                    continue
                changed |= self._push(t, I.formula(t.src, P.X))
                if deadline and time.time() > deadline:
                    raise TimeoutError("fixpoint")
            if self.verbose:
                print("    round %d: %d atoms, %d classes, %d queries" % (
                    rnd, I.size(), sum(len(c) for c in I.cls.values()), self.queries))
            if not changed:
                return I
        raise RuntimeError("no fixpoint in %d rounds" % max_rounds)

    def bad_states(self, limit=1):
        """Models of I and bad: [(name, loc, point)]."""
        P, I = self.P, self.inv
        out = []
        for name, loc, c in P.bads:
            s = z3.Solver()
            s.add(I.formula(loc, P.X), c, *P.assumed(loc))
            for _ in range(limit):
                if s.check() != z3.sat:
                    break
                m = s.model()
                pt = {v: m.eval(P.X[v], model_completion=True).as_long() for v in P.vars}
                out.append((name, loc, pt))
                s.add(z3.Or([P.X[v] != pt[v] for v in P.vars]))
        return out


def check(P, formulas, quiet=False, samples=()):
    """Independent re-check of an invariant given as {loc: Z3 formula over P.X}: start, every transition, every
    bad region, each with a fresh solver, and that the given sample states satisfy it. Returns (ok, failures)."""
    Xp = {v: z3.Int(v + "'") for v in P.vars}
    sub = [(P.X[v], Xp[v]) for v in P.vars]
    fails, n = [], 0

    def unsat(tag, *fs):
        nonlocal n
        n += 1
        s = z3.Solver()
        s.add(*fs)
        r = s.check()
        if r != z3.unsat:
            fails.append((tag, str(r), s.model() if r == z3.sat else None))

    for loc, _pt, cond in P.inits:
        unsat("start@%s" % loc, cond, *P.assumed(loc), z3.Not(formulas[loc]))
    for loc, pt in samples:
        f = z3.simplify(z3.substitute(formulas[loc], *[(P.X[v], z3.IntVal(pt[v])) for v in P.vars]))
        if not z3.is_true(f):
            fails.append(("sample@%s" % loc, str(pt), None))
    for t in P.trans:
        unsat("keep %s" % t.name, formulas[t.src], t.guard, *P.assumed(t.src),
              *[Xp[v] == t.update.get(v, P.X[v]) for v in P.vars], z3.Not(z3.substitute(formulas[t.dst], *sub)))
    for name, loc, c in P.bads:
        unsat("exclude %s" % name, formulas[loc], c, *P.assumed(loc))
    if not quiet:
        print("  check: %d implications and %d sample states, %d failures" % (n, len(samples), len(fails)))
        for f in fails[:5]:
            print("   ", f[0], f[1])
    return not fails, fails
