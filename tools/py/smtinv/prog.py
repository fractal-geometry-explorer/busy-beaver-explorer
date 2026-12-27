"""Counter programs for smtinv: named integer variables, control locations, guarded transitions.

    P = Prog(["a", "c"])                                  # one location "q" unless locs=[...] is given
    P.init({"a": 74, "c": 30})                            # a start point, or P.init("a >= 4, c == 30") (a region)
    P.rule("even_small", "c % 2 == 0, c <= a + 8", {"a": "a + 12 - c", "c": "3*c - 6"})
    P.rule("ret", "gp == 3*H + 4", {"H": "gp"}, inputs=["gp"])       # fresh input: nondeterminism
    P.bad("halt", "c % 2 == 0, c > a + 8, c <= a + 12")

Guards and updates are Python expressions over the variable names, with `%` and `/` (integer division) by
positive constants, comparisons, and And/Or/Not/Implies/If. A comma separated string is a conjunction. They
are kept twice: as Z3 terms (for the solver) and compiled to Python (for fast concrete runs).

`from_system(S, bad, init)` converts a budgetlp `System`; `from_chc(name)` converts an entry of
`tools/chc/maps.py`.
"""
import random

import z3

_NS = {"And": z3.And, "Or": z3.Or, "Not": z3.Not, "Implies": z3.Implies, "If": z3.If, "__builtins__": {}}


def _split(s):
    """Split a guard string at top-level commas."""
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur)
    return [x.strip() for x in out if x.strip()]


def to_py(e):
    """Python source for a Z3 integer/boolean term (Z3's div and mod agree with // and % for positive divisors)."""
    k = e.decl().kind()
    ch = [to_py(c) for c in e.children()]
    if z3.is_int_value(e):
        return "(%d)" % e.as_long()
    if z3.is_true(e):
        return "True"
    if z3.is_false(e):
        return "False"
    if k == z3.Z3_OP_UNINTERPRETED and not ch:
        return "v[%r]" % e.decl().name()
    ops = {z3.Z3_OP_ADD: " + ", z3.Z3_OP_MUL: " * ", z3.Z3_OP_AND: " and ", z3.Z3_OP_OR: " or "}
    if k in ops:
        return "(" + ops[k].join(ch) + ")"
    bin_ = {z3.Z3_OP_SUB: "-", z3.Z3_OP_IDIV: "//", z3.Z3_OP_MOD: "%", z3.Z3_OP_LE: "<=", z3.Z3_OP_GE: ">=",
            z3.Z3_OP_LT: "<", z3.Z3_OP_GT: ">", z3.Z3_OP_EQ: "==", z3.Z3_OP_DISTINCT: "!=", z3.Z3_OP_IFF: "=="}
    if k in bin_ and len(ch) == 2:
        return "(%s %s %s)" % (ch[0], bin_[k], ch[1])
    if k == z3.Z3_OP_SUB:
        return "(" + " - ".join(ch) + ")"
    if k == z3.Z3_OP_UMINUS:
        return "(-%s)" % ch[0]
    if k == z3.Z3_OP_NOT:
        return "(not %s)" % ch[0]
    if k == z3.Z3_OP_IMPLIES:
        return "((not %s) or %s)" % (ch[0], ch[1])
    if k == z3.Z3_OP_ITE:
        return "(%s if %s else %s)" % (ch[1], ch[0], ch[2])
    raise ValueError("cannot compile %s" % e)


def compile_py(e):
    return eval("lambda v: " + to_py(e), {})


class Tr:
    def __init__(self, name, src, dst, inputs, guard, update):
        self.name, self.src, self.dst, self.inputs = name, src, dst, inputs
        self.guard, self.update = guard, update          # Z3 Bool; {var: Z3 Int term}
        self.guard_py = self.update_py = None


class Prog:
    def __init__(self, vars, locs=("q",)):
        self.vars = list(vars)
        self.locs = list(locs)
        self.X = {v: z3.Int(v) for v in self.vars}
        self.trans, self.inits, self.bads, self.assumes = [], [], [], []

    # ---- parsing ------------------------------------------------------------------------------------------
    def ns(self, inputs=()):
        d = dict(_NS)
        d.update(self.X)
        for u in inputs:
            d[u] = z3.Int(u)
        return d

    def term(self, s, inputs=()):
        if isinstance(s, (z3.ExprRef,)):
            return s
        if isinstance(s, bool):
            return z3.BoolVal(s)
        if isinstance(s, int):
            return z3.IntVal(s)
        r = eval(s, self.ns(inputs))
        if isinstance(r, bool):
            return z3.BoolVal(r)
        return z3.IntVal(r) if isinstance(r, int) else r

    def cond(self, s, inputs=()):
        if isinstance(s, (list, tuple)):
            return z3.And([self.cond(x, inputs) for x in s]) if s else z3.BoolVal(True)
        if isinstance(s, str):
            parts = _split(s)
            return z3.And([self.term(p, inputs) for p in parts]) if len(parts) != 1 else self.term(parts[0], inputs)
        return self.term(s, inputs)

    # ---- building -----------------------------------------------------------------------------------------
    def rule(self, name, guard=True, update=None, inputs=(), src=None, dst=None):
        src = src or self.locs[0]
        g = self.cond(guard, inputs)
        up = {v: self.term(e, inputs) for v, e in (update or {}).items()}
        for v in up:
            assert v in self.vars, "update of unknown variable %r" % v
        t = Tr(name, src, dst or src, list(inputs), g, up)
        t.guard_py = compile_py(g)
        t.update_py = {v: compile_py(z3.IntVal(e) if isinstance(e, int) else e) for v, e in up.items()}
        self.trans.append(t)
        return self

    def init(self, where, loc=None):
        """A start point ({var: value}) or a start region (a condition)."""
        loc = loc or self.locs[0]
        if isinstance(where, dict):
            self.inits.append((loc, dict(where), z3.And([self.X[v] == x for v, x in where.items()])))
        else:
            self.inits.append((loc, None, self.cond(where)))
        return self

    def bad(self, name, cond, loc=None):
        self.bads.append((name, loc or self.locs[0], self.cond(cond)))
        return self

    def assume(self, cond, loc=None):
        """A condition taken for granted at `loc` (all locations if None), for example a parameter range."""
        self.assumes.append((loc, self.cond(cond)))
        return self

    def assumed(self, loc):
        return [c for l, c in self.assumes if l is None or l == loc]

    # ---- concrete runs ------------------------------------------------------------------------------------
    def start_points(self, per_region=4, seed=0):
        pts = []
        for loc, pt, cond in self.inits:
            if pt is not None and len(pt) == len(self.vars):
                pts.append((loc, pt))
                continue
            s = z3.Solver()
            s.set("random_seed", seed)
            s.add(cond, *self.assumed(loc))
            for _ in range(per_region):
                if s.check() != z3.sat:
                    break
                m = s.model()
                p = {v: m.eval(self.X[v], model_completion=True).as_long() for v in self.vars}
                pts.append((loc, p))
                s.add(z3.Or([self.X[v] != p[v] for v in self.vars]))
        return pts

    def successors(self, loc, pt, rng=None, max_inputs=3):
        """All (transition, next location, next point) from a concrete state. Inputs are solved by Z3."""
        out = []
        for t in self.trans:
            if t.src != loc:
                continue
            if not t.inputs:
                if t.guard_py(pt):
                    q = dict(pt)
                    for v, f in t.update_py.items():
                        q[v] = f(pt)
                    out.append((t, t.dst, q))
                continue
            s = z3.Solver()
            s.add(z3.substitute(t.guard, *[(self.X[v], z3.IntVal(pt[v])) for v in self.vars]))
            us = [z3.Int(u) for u in t.inputs]
            for _ in range(max_inputs):
                if s.check() != z3.sat:
                    break
                m = s.model()
                env = dict(pt)
                for u, U in zip(t.inputs, us):
                    env[u] = m.eval(U, model_completion=True).as_long()
                q = dict(pt)
                for v, f in t.update_py.items():
                    q[v] = f(env)
                out.append((t, t.dst, q))
                s.add(z3.Or([U != env[u] for u, U in zip(t.inputs, us)]))
        return out

    def is_bad(self, loc, pt):
        for name, l, c in self.bads:
            if l == loc and compile_cached(c)(pt):
                return name
        return None

    def run(self, steps, seed=0, start=None):
        """Random run(s) from the start points: list of (loc, point). Stops a run at a bad or stuck state and
        reports it in the second result: ('bad', name, step) or ('stuck', None, step), else None."""
        rng = random.Random(seed)
        out, event = [], None
        for loc, pt in ([start] if start else self.start_points(seed=seed)):
            for i in range(steps):
                out.append((loc, pt))
                b = self.is_bad(loc, pt)
                if b:
                    event = event or ("bad", b, i, (loc, pt))
                    break
                nx = self.successors(loc, pt, rng)
                if not nx:
                    event = event or ("stuck", None, i, (loc, pt))
                    break
                _, loc, pt = rng.choice(nx)
        return out, event


_cc = {}


def compile_cached(e):
    k = e.get_id()
    if k not in _cc:
        _cc[k] = (e, compile_py(e))
    return _cc[k][1]


# ---- adapters ---------------------------------------------------------------------------------------------
def from_system(S, bad=(), init=()):
    """A budgetlp System (rules.py) with its bad regions and start points, as a Prog. Facts marked assume
    become assumptions; the other facts become extra bad regions (their negation), so they are proved too."""
    from budgetlp.lin import ONE
    P = Prog(S.vars, S.controls)

    def lin(e, env):
        t = z3.IntVal(0)
        for k, c in e.c.items():
            assert c.denominator == 1
            t = t + int(c) * (1 if k == ONE else env[k])
        return z3.simplify(t)

    for inst in S.instances():
        r = inst.rule
        env = P.ns(r.inputs)
        g = [env[v] % S.N == x for v, x in inst.res.items()] if S.N > 1 else []
        for c in r.guard:
            g.append(lin(c.e, env) >= 0 if c.sense == ">=" else lin(c.e, env) == 0)
        up = {v: lin(e, env) for v, e in r.update.items()}
        P.rule(inst.tag, z3.And(g) if g else True, up, inputs=r.inputs, src=r.src, dst=r.dst)
    for name, c, ctl, assume in S.facts:
        z = lin(c.e, P.X) >= 0 if c.sense == ">=" else lin(c.e, P.X) == 0
        for q in ([ctl] if ctl else S.controls):
            if assume:
                P.assume(z, q)
            else:
                P.bad("fact " + name, z3.Not(z), q)
    for i, (ctl, when, cons) in enumerate(bad):
        from budgetlp.lin import parse_cons
        cs = [parse_cons(c, S.vars) for c in cons]
        zs = [lin(c.e, P.X) >= 0 if c.sense == ">=" else lin(c.e, P.X) == 0 for c in cs]
        for res in S.residues():
            env = dict(zip(S.track, res))
            if when is not None and not when(env):
                continue
            rz = [P.X[v] % S.N == x for v, x in env.items()] if S.N > 1 else []
            for q in ([ctl] if ctl else S.controls):
                P.bad("bad%d%s" % (i, list(res)), z3.And(rz + zs), q)
    for (q, _res), pt in init:
        P.init(pt, q)
    return P


def _chc_maps():
    import importlib.util
    import os
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "chc", "maps.py")
    spec = importlib.util.spec_from_file_location("chc_maps", p)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.M


def from_chc(name, maps=None):
    """An entry of tools/chc/maps.py: (number of variables, start, rules(vars) -> [(guard, target)])."""
    maps = maps or _chc_maps()
    n, start, f = maps[name]
    vs = ["x%d" % i for i in range(n)]
    P = Prog(vs)
    P.init(dict(zip(vs, start)))
    for i, (g, tgt) in enumerate(f([P.X[v] for v in vs])):
        if isinstance(tgt, str):
            P.bad("%s%d" % (tgt, i), g)
        else:
            P.rule("r%d" % i, g, {v: (z3.IntVal(e) if isinstance(e, int) else e) for v, e in zip(vs, tgt)})
    return P
