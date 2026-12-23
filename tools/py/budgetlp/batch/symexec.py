"""Symbolic execution of a Lean counter map (read by `leanmap.py`) into guarded affine rules.

The map is run on symbolic Nat values (linear expressions over the source state's counters). Every test the map
makes on a symbolic value (a comparison, a remainder, a truncated subtraction, min/max, a numeric pattern) forks
the run; each complete path is one rule:

    source shape, linear guard, residues known of the source counters, result (a value with affine counters).

Division by a constant is exact on a path because the path fixes the residue: x / 3 = (x - r) / 3. Products of
two symbolic values, powers with a symbolic exponent and lists are not expressible: `Unsupported`.
"""
import itertools
from fractions import Fraction
from math import gcd

from ..lin import Lin, Cons, ONE
from .leanmap import Evaluator, Unsupported, NoMatch, C, mk_tuple, OPAQUE


def lcm(a, b):
    return a * b // gcd(a, b)


class Path:
    def __init__(self, decisions, feasible):
        self.dec, self.i, self.widths = list(decisions), 0, []
        self.cons = []          # Cons, each true on this path
        self.know = {}          # var -> (modulus, residue)
        self.feasible = feasible

    def choose(self, n):
        if n == 1:
            return 0
        if self.i < len(self.dec):
            c = self.dec[self.i]
        else:
            c = 0
            self.dec.append(0)
        self.widths.append(n)
        self.i += 1
        return c


class Infeasible(Exception):
    pass




class SymOps:
    """Nat operations on ints and Lin values, forking through the current Path."""

    def __init__(self, nonneg_vars, max_mod=720):
        self.path = None
        self.nonneg = list(nonneg_vars)
        self.max_mod = max_mod

    # -- helpers
    @staticmethod
    def sym(x):
        return isinstance(x, Lin)

    @staticmethod
    def lift(x):
        if isinstance(x, Lin):
            return x
        if isinstance(x, bool) or not isinstance(x, (int, Fraction)):
            raise Unsupported("arithmetic on %r" % (x,))
        return Lin.const(x)

    @staticmethod
    def concrete(e):
        """int if the expression is constant."""
        if not e.vars():
            v = e[ONE]
            if v.denominator != 1:
                raise Unsupported("non-integer constant")
            return int(v)
        return None

    def assume(self, cons_options):
        """Fork over alternative constraint lists; keep the feasible ones. Returns the index chosen."""
        P = self.path
        ok = [k for k, cs in enumerate(cons_options) if P.feasible(P.cons + cs, P.know)]
        if not ok:
            raise Infeasible()
        k = ok[P.choose(len(ok))]
        for c in cons_options[k]:
            if not any(repr(c) == repr(x) for x in P.cons):
                P.cons.append(c)
        return k

    # -- operations
    def bin(self, op, a, b):
        if a is OPAQUE or b is OPAQUE:
            return OPAQUE  # also for - / %: the value stays unknown, and any test on it is refused
        if not self.sym(a) and not self.sym(b):
            if isinstance(a, bool) or isinstance(b, bool) or not isinstance(a, int) or not isinstance(b, int):
                raise Unsupported("arithmetic on %r, %r" % (a, b))
            if op == "+":
                return a + b
            if op == "-":
                return max(0, a - b)
            if op == "*":
                return a * b
            if op == "/":
                return a // b if b else 0
            if op == "%":
                return a % b if b else a
            if op == "^":
                return a ** b
            raise Unsupported(op)
        A, B = self.lift(a), self.lift(b)
        if op == "+":
            return self.norm(A + B)
        if op == "-":
            d = A - B
            k = self.assume([[d >= 0], [d <= -1]])
            return self.norm(d) if k == 0 else 0
        if op == "*":
            ca, cb = (None if A.vars() else A[ONE]), (None if B.vars() else B[ONE])
            if ca is not None:
                return self.norm(B * ca)
            if cb is not None:
                return self.norm(A * cb)
            return OPAQUE
        if op in ("/", "%"):
            if B.vars():
                raise Unsupported("division by a symbolic value")
            n = int(B[ONE])
            if n == 0:
                return 0 if op == "/" else a
            r = self.residue(A, n)
            return r if op == "%" else self.norm((A - r) / n)
        if op == "^":
            raise Unsupported("power with a symbolic argument")
        raise Unsupported(op)

    def norm(self, e):
        c = self.concrete(e) if not e.vars() else None
        return c if c is not None else e

    def sub_exact(self, a, b):
        if a is OPAQUE:
            raise Unsupported("pattern on a nonlinear value")
        return self.norm(self.lift(a) - self.lift(b)) if self.sym(a) or self.sym(b) else a - b

    def residue(self, e, n):
        """e mod n on this path, forking on the residues of the variables it depends on."""
        D = 1
        for k in list(e.vars()) + [ONE]:
            D = lcm(D, e[k].denominator)
        M = D * n
        total = int(e[ONE] * D)
        for v in sorted(e.vars()):
            a = int(e[v] * D)
            need = M // gcd(a, M)
            total += a * self.refine(v, need)
        total %= M
        if total % D:
            raise Unsupported("non-integer value %s" % (e,))
        return (total // D) % n

    def refine(self, v, need):
        P = self.path
        m, r = P.know.get(v, (1, 0))
        L = lcm(m, need)
        if L != m:
            if L > self.max_mod:
                raise Unsupported("residue modulus %d too large" % L)
            opts = [x for x in range(L) if x % m == r and P.feasible(P.cons, dict(P.know, **{v: (L, x)}))]
            if not opts:
                raise Infeasible()
            x = opts[P.choose(len(opts))]
            P.know[v] = (L, x)
            m, r = L, x
        return r % need

    def cmp(self, op, a, b):
        if a is OPAQUE or b is OPAQUE:
            raise Unsupported("comparison of a nonlinear value")
        if not self.sym(a) and not self.sym(b):
            return {"=": a == b, "≠": a != b, "<": a < b, "≤": a <= b, ">": a > b, "≥": a >= b}[op]
        A, B = self.lift(a), self.lift(b)
        d = A - B
        if op in ("=", "≠"):
            k = self.assume([[Cons(d, "==")], [d <= -1], [d >= 1]])
            return (k == 0) == (op == "=")
        if op == "<":
            return self.assume([[d <= -1], [d >= 0]]) == 0
        if op == "≤":
            return self.assume([[d <= 0], [d >= 1]]) == 0
        if op == ">":
            return self.assume([[d >= 1], [d <= 0]]) == 0
        if op == "≥":
            return self.assume([[d >= 0], [d <= -1]]) == 0
        raise Unsupported(op)

    def minmax(self, which, a, b):
        if a is OPAQUE or b is OPAQUE:
            raise Unsupported("min/max of a nonlinear value")
        le = self.cmp("≤", a, b)
        return (a if le else b) if which == "min" else (b if le else a)


# ------------------------------------------------------------------------------------------------ feasibility
def make_feasible(nonneg):
    """Rational feasibility of a constraint list (plus v >= 0), with single-variable integer/residue sharpening."""
    import numpy as np
    from scipy.optimize import linprog
    cache = {}

    def feasible(cons, know):
        key = (tuple(sorted(repr(c) for c in cons)), tuple(sorted(know.items())))
        if key in cache:
            return cache[key]
        rows = tighten(cons, know)
        if rows is None:
            cache[key] = False
            return False
        names = sorted({v for c in rows for v in c.e.vars()})
        if not names:
            ok = all(c.holds({}) for c in rows)
            cache[key] = ok
            return ok
        idx = {v: i for i, v in enumerate(names)}
        Aub, bub, Aeq, beq = [], [], [], []
        for c in rows:
            row = [0.0] * len(names)
            for v in c.e.vars():
                row[idx[v]] = float(c.e[v])
            if c.sense == ">=":
                Aub.append([-x for x in row])
                bub.append(float(c.e[ONE]))
            else:
                Aeq.append(row)
                beq.append(-float(c.e[ONE]))
        res = linprog([0.0] * len(names), A_ub=np.array(Aub) if Aub else None, b_ub=bub or None,
                      A_eq=np.array(Aeq) if Aeq else None, b_eq=beq or None,
                      bounds=[(0, None) if v in nonneg else (None, None) for v in names], method="highs")
        ok = res.status != 2
        cache[key] = ok
        return ok

    return feasible


def tighten(cons, know):
    """Sharpen single-variable bounds with the residues in `know` (x >= lo and x = r mod m gives the next
    member of the class). Returns the constraint list with sharpened bounds added, or None if some variable's
    class is empty."""
    lo, hi = {}, {}
    out = list(cons)
    for c in cons:
        vs = c.e.vars()
        if len(vs) != 1:
            continue
        v = next(iter(vs))
        a, b = c.e[v], c.e[ONE]
        bound = -b / a
        if c.sense == "==":
            if bound.denominator != 1:
                return None
            lo[v] = max(lo.get(v, bound), bound)
            hi[v] = min(hi.get(v, bound), bound)
        elif a > 0:
            lo[v] = max(lo.get(v, bound), bound)
        else:
            hi[v] = min(hi.get(v, bound), bound)
    for v in set(lo) | set(hi) | set(know):
        m, r = know.get(v, (1, 0))
        l = lo.get(v, Fraction(0))
        l = max(l, Fraction(0))
        l = -((-l.numerator) // l.denominator)  # ceil
        l += (r - l) % m
        if v in hi:
            h = hi[v].numerator // hi[v].denominator
            h -= (h - r) % m
            if h < l:
                return None
            out.append(Lin.var(v) <= h)
        if l > 0:
            out.append(Lin.var(v) >= l)
    return out


# --------------------------------------------------------------------------------------------------- shapes
class Shapes:
    """The symbolic inhabitants of a Lean type: a finite set of shapes (constructor skeletons), each with named
    Nat leaves."""

    def __init__(self, module):
        self.m = module

    def parse_type(self, t):
        t = t.strip()
        while t.startswith("(") and self._balanced(t[1:-1]) and t.endswith(")"):
            t = t[1:-1].strip()
        parts = self._split(t, "×")
        if len(parts) > 1:
            return ("prod", [self.parse_type(p) for p in parts])
        if t in ("Nat", "ℕ"):
            return ("nat",)
        if t == "Bool":
            return ("bool",)
        if t.startswith("Option "):
            return ("option", self.parse_type(t[7:]))
        if t in self.m.inductives:
            return ("ind", t)
        if t in self.m.structs:
            return ("struct", t)
        d = self.m.raw.get(t)
        raise Unsupported("type %s" % t)

    @staticmethod
    def _balanced(s):
        d = 0
        for ch in s:
            d += ch == "("
            d -= ch == ")"
            if d < 0:
                return False
        return d == 0

    @staticmethod
    def _split(t, sep):
        depth, cur, out = 0, "", []
        for ch in t:
            depth += ch == "("
            depth -= ch == ")"
            if ch == sep and depth == 0:
                out.append(cur.strip())
                cur = ""
            else:
                cur += ch
        out.append(cur.strip())
        return out

    def inhabitants(self, ty, hint="x", depth=0):
        """Yield (label, builder) where builder(names) -> value and consumes len(leaves) names;
        represented as (label, leaves:[hint], make(list_of_values) -> value)."""
        if depth > 3:
            raise Unsupported("recursive type")
        k = ty[0]
        if k == "nat":
            return [("", [hint], lambda vs: vs[0])]
        if k == "bool":
            return [("t", [], lambda vs: True), ("f", [], lambda vs: False)]
        if k == "option":
            inner = self.inhabitants(ty[1], hint, depth + 1)
            out = [("none", [], lambda vs: C("none"))]
            for lab, leaves, mk in inner:
                out.append(("some" + lab, leaves, (lambda mk: lambda vs: C("some", mk(vs)))(mk)))
            return out
        if k == "prod" or k == "struct":
            if k == "struct":
                comps = [(n, self.parse_type(t)) for n, t in self.m.structs[ty[1]]]
            else:
                comps = [("%s%d" % (hint, i), c) for i, c in enumerate(ty[1])]
            return self._product(comps, depth, mk_tuple)
        if k == "ind":
            out = []
            for cname, args in self.m.inductives[ty[1]]:
                comps = [(n, self.parse_type(t)) for n, t in args]
                for lab, leaves, mk in self._product(comps, depth, (lambda cname: lambda items: C(cname, *items))(cname)):
                    out.append((cname + lab, leaves, mk))
            return out
        raise Unsupported("type %r" % (ty,))

    def _product(self, comps, depth, wrap):
        subs = [self.inhabitants(t, n, depth + 1) for n, t in comps]
        out = []
        for combo in itertools.product(*subs):
            lab = "".join(c[0] for c in combo)
            leaves = [l for c in combo for l in c[1]]

            def mk(vs, combo=combo):
                items, i = [], 0
                for c in combo:
                    items.append(c[2](vs[i:i + len(c[1])]))
                    i += len(c[1])
                return wrap(items)
            out.append((lab, leaves, mk))
        return out

    def classify(self, ty, v):
        """(label, leaf values) of a value of type ty; raises Unsupported if it does not conform."""
        k = ty[0]
        if k == "nat":
            if v is OPAQUE:
                raise Unsupported("a counter of the next state is nonlinear (product of two counters)")
            if isinstance(v, bool) or not isinstance(v, (int, Lin)):
                raise Unsupported("expected Nat, got %r" % (v,))
            return "", [v]
        if k == "bool":
            if not isinstance(v, bool):
                raise Unsupported("expected Bool, got %r" % (v,))
            return ("t" if v else "f"), []
        if k == "option":
            if v == C("none"):
                return "none", []
            lab, leaves = self.classify(ty[1], v[2][0])
            return "some" + lab, leaves
        if k in ("prod", "struct"):
            tys = ty[1] if k == "prod" else [self.parse_type(t) for _, t in self.m.structs[ty[1]]]
            lab, leaves, cur = "", [], v
            for i, t in enumerate(tys):
                if i < len(tys) - 1:
                    if not (isinstance(cur, tuple) and cur and cur[0] == "T"):
                        raise Unsupported("expected a tuple, got %r" % (cur,))
                    item, cur = cur[1], cur[2]
                else:
                    item = cur
                l, ls = self.classify(t, item)
                lab += l
                leaves += ls
            return lab, leaves
        if k == "ind":
            if not (isinstance(v, tuple) and v and v[0] == "C"):
                raise Unsupported("expected %s, got %r" % (ty[1], v))
            for cname, args in self.m.inductives[ty[1]]:
                if cname == v[1] and len(args) == len(v[2]):
                    lab, leaves = cname, []
                    for (n, t), x in zip(args, v[2]):
                        l, ls = self.classify(self.parse_type(t), x)
                        lab += l
                        leaves += ls
                    return lab, leaves
            raise Unsupported("constructor %s of %s" % (v[1], ty[1]))
        raise Unsupported("type %r" % (ty,))


class Rule:
    def __init__(self, src, vars, cons, know, kind, dst=None, upd=None, label=""):
        self.src, self.vars, self.cons, self.know = src, vars, cons, know
        self.kind, self.dst, self.upd, self.label = kind, dst, upd, label   # kind: 'ok' | 'bad'

    def __repr__(self):
        g = " ∧ ".join(repr(c) for c in self.cons) or "true"
        k = " ".join("%s≡%d(%d)" % (v, r, m) for v, (m, r) in sorted(self.know.items()) if m > 1)
        rhs = "%s %s" % (self.dst, self.upd) if self.kind == "ok" else "BAD:" + self.label
        return "%s | %s %s -> %s" % (self.src, g, k, rhs)


def extract(module, entry, state_type=None, post=None, max_paths=20000, bad_ctors=("halt", "stuck", "small")):
    """All rules of `entry`. The state is the tuple of its arguments. `post(value)` may turn a result into
    ('ok', state value) / ('bad', label); by default `none`/halt-like constructors are bad, `some x` and
    `.ok ...` give the next state. Returns (shapes, state type, rules)."""
    d = module.get(entry)
    if d is None:
        raise Unsupported("no def %s" % entry)
    SH = Shapes(module)
    if len(d.params) == 1:
        sty = SH.parse_type(d.params[0][1])
        hints = d.params[0][0]
    else:
        sty = ("prod", [SH.parse_type(t) for _, t in d.params])
        hints = None
    inh = SH.inhabitants(sty, "x")
    if hints is None:  # use the parameter names as leaf names
        pass
    rules = []
    shapes = {}
    for lab, leaves, mk in inh:
        names = ["%s.%s%d" % (lab or "s", l, i) for i, l in enumerate(leaves)]
        shapes[lab or "s"] = names
    for lab, leaves, mk in inh:
        src = lab or "s"
        names = shapes[src]
        feasible = make_feasible(set(names))
        stack = [[]]
        while stack:
            dec = stack.pop()
            ops = SymOps(names)
            P = Path(dec, feasible)
            ops.path = P
            ev = Evaluator(module, ops)
            val = mk([Lin.var(n) for n in names])
            args = [val] if len(d.params) == 1 else _untuple(val, len(d.params))
            try:
                out = ev.call(entry, args, top=True)
                res = classify_result(SH, sty, out, post, bad_ctors, len(d.params))
            except Infeasible:
                res = None
            except NoMatch:
                res = ("bad", "nomatch")
            # schedule siblings
            for i in range(len(P.widths) - 1, len(dec) - 1, -1):
                for alt in range(1, P.widths[i]):
                    stack.append(P.dec[:i] + [alt])
            if res is None:
                continue
            if res[0] == "bad":
                rules.append(Rule(src, names, list(P.cons), dict(P.know), "bad", label=res[1]))
            else:
                dlab, dleaves = res[1]
                rules.append(Rule(src, names, list(P.cons), dict(P.know), "ok", dst=dlab or "s",
                                  upd=[SymOps.lift(x) for x in dleaves]))
            if len(rules) > max_paths:
                raise Unsupported("more than %d paths" % max_paths)
    return shapes, sty, rules


def _untuple(v, n):
    out = []
    for i in range(n - 1):
        out.append(v[1])
        v = v[2]
    out.append(v)
    return out


def classify_result(SH, sty, out, post, bad_ctors, nparams):
    if post is not None:
        r = post(out)
        if r is not None:
            if r[0] == "bad":
                return r
            out = r[1]
    if isinstance(out, tuple) and out and out[0] == "C":
        if out[1] == "none" and sty[0] != "option":
            return ("bad", "halt")
        if out[1] in bad_ctors and not out[2]:
            return ("bad", out[1])
        if out[1] == "some" and sty[0] != "option":
            out = out[2][0]
        elif out[1] in ("ok", "ev", "to") and not (sty[0] == "ind"):
            out = mk_tuple(list(out[2]))
    try:
        return ("ok", SH.classify(sty, out))
    except Unsupported:
        # a longer tuple (state, extra outputs such as a step count): keep the leading components
        if sty[0] == "prod" and isinstance(out, tuple) and out and out[0] == "T":
            items, cur = [], out
            while isinstance(cur, tuple) and cur and cur[0] == "T":
                items.append(cur[1])
                cur = cur[2]
            items.append(cur)
            n = len(sty[1])
            if len(items) > n:
                return ("ok", SH.classify(sty, mk_tuple(items[:n])))
        raise
