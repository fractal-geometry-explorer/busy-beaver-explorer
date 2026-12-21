"""laptool: find and check 'laps' (PR 78/79 attractor technique) in an exact accelerated run.

A lap is a stretch of the run from a hub configuration C(x) back to a configuration of the same shape C(f(x)),
where x are the long counts at the hub and f is affine, such that every branch the simulator takes on the way
(a comparison of a count with a constant, a residue of a count) is the same for every x in a set S, and S is
mapped into itself.  Then the lap repeats forever.

The tool is generic over the step function: anything written with ordinary integer arithmetic and comparisons
(the wordsim macro simulator on run-length tapes, a fitted list map, ...) can be replayed with `Sym` counts.  A
`Sym` carries a concrete value (the run being replayed) and an affine form over hub variables; every comparison
or residue the code evaluates is answered by the concrete value and recorded as a constraint on the variables.
After the replay, the recorded constraints describe exactly the set of x for which the same branches are taken
(the code's control flow depends on counts only through these operations), and the outputs are affine in x.

  replay(step, cfg, hubvars, is_hub)  -> (new cfg with affine counts, constraints, nsteps)
  Lap.check()                         -> conditions for the lap to repeat: constraints along f^i(x)

Constraints are kept as (form, op, c) with op in {'>=', '==', 'mod'}: form >= c, form == c, form = c (mod m).

Trust level: trusted computation (Python), no proof; a lap found here is the input of a Coq/Lean proof.
"""
from fractions import Fraction
import math

LOG = []        # constraints recorded by the current replay
RECORD = [True]


class Form:
    """affine form: const + sum coef[v] * v (coefficients Fractions)"""
    __slots__ = ('c', 'a')

    def __init__(self, c=0, a=None):
        self.c = Fraction(c)
        self.a = {k: Fraction(v) for k, v in (a or {}).items() if v}

    def __add__(self, o):
        o = o if isinstance(o, Form) else Form(o)
        a = dict(self.a)
        for k, v in o.a.items():
            a[k] = a.get(k, 0) + v
        return Form(self.c + o.c, a)

    def scale(self, s):
        return Form(self.c * s, {k: v * s for k, v in self.a.items()})

    def __sub__(self, o):
        o = o if isinstance(o, Form) else Form(o)
        return self + o.scale(-1)

    def const(self):
        return not self.a

    def ev(self, env):
        return self.c + sum(v * env[k] for k, v in self.a.items())

    def subst(self, sub):
        """sub: var -> Form"""
        r = Form(self.c)
        for k, v in self.a.items():
            r = r + sub[k].scale(v)
        return r

    def __eq__(self, o):
        o = o if isinstance(o, Form) else Form(o)
        return self.c == o.c and self.a == o.a

    def __hash__(self):
        return hash((self.c, tuple(sorted(self.a.items()))))

    def __repr__(self):
        t = []
        for k in sorted(self.a):
            v = self.a[k]
            t.append(('%s*%s' % (v, k)) if v != 1 else k)
        if self.c or not t:
            t.append(str(self.c))
        return ' + '.join(t)


def _rec(form, op, c):
    if RECORD[0] and not form.const():
        LOG.append((form, op, c))


class Sym:
    """an integer with a concrete value and an affine form; comparisons are recorded"""
    __slots__ = ('v', 'f')

    def __init__(self, v, f):
        self.v = v
        self.f = f

    @staticmethod
    def of(x):
        return x if isinstance(x, Sym) else Sym(x, Form(x))

    def _mk(self, v, f):
        return v if f.const() else Sym(v, f)

    def __add__(self, o):
        o = Sym.of(o)
        return self._mk(self.v + o.v, self.f + o.f)
    __radd__ = __add__

    def __sub__(self, o):
        o = Sym.of(o)
        return self._mk(self.v - o.v, self.f - o.f)

    def __rsub__(self, o):
        return Sym.of(o) - self

    def __neg__(self):
        return self._mk(-self.v, self.f.scale(-1))

    def __mul__(self, o):
        if isinstance(o, Sym):
            if o.f.const():
                o = o.v
            elif self.f.const():
                return o * self.v
            else:
                raise TypeError('product of two symbolic counts: not affine')
        return self._mk(self.v * o, self.f.scale(o))
    __rmul__ = __mul__

    def __divmod__(self, m):
        assert isinstance(m, int) and m > 0
        r = self.v % m
        if m > 1:
            _rec(self.f, 'mod', (r, m))
        return self._mk((self.v - r) // m, (self.f - r).scale(Fraction(1, m))), r

    def __floordiv__(self, m):
        return divmod(self, m)[0]

    def __mod__(self, m):
        return divmod(self, m)[1]

    # comparisons with constants or other Syms: record  (self - o) >= 0 / == 0 / <= ...
    def _cmp(self, o):
        o = Sym.of(o)
        return self.v - o.v, self.f - o.f

    def __ge__(self, o):
        d, f = self._cmp(o)
        res = d >= 0
        _rec(f if res else f.scale(-1), '>=', 0 if res else 1)
        return res

    def __gt__(self, o):
        d, f = self._cmp(o)
        res = d > 0
        _rec(f if res else f.scale(-1), '>=', 1 if res else 0)
        return res

    def __le__(self, o):
        return not self.__gt__(o)

    def __lt__(self, o):
        return not self.__ge__(o)

    def __eq__(self, o):
        d, f = self._cmp(o)
        if d == 0:
            _rec(f, '==', 0)
            return True
        # d != 0: record which side
        _rec(f if d > 0 else f.scale(-1), '>=', 1)
        return False

    def __ne__(self, o):
        return not self.__eq__(o)

    def __index__(self):
        _rec(self.f, '==', self.v)
        return self.v

    __int__ = __index__

    def __bool__(self):
        return self.__ne__(0)

    def __hash__(self):
        raise TypeError('symbolic count used as a key')

    def __repr__(self):
        return '<%s = %s>' % (self.f, self.v)

    def bit_length(self):
        return self.v.bit_length()


def val(x):
    return x.v if isinstance(x, Sym) else x


def form(x):
    return x.f if isinstance(x, Sym) else Form(x)


def simplify(cons):
    """drop duplicates and constraints implied by a stronger one on the same form"""
    best = {}
    out = []
    for f, op, c in cons:
        if op == '>=':
            key = (tuple(sorted(f.a.items())),)
            cc = c - f.c
            if key not in best or cc > best[key][1]:
                best[key] = (f, cc)
        else:
            out.append((f, op, c))
    for key, (f, cc) in best.items():
        out.append((Form(0, f.a), '>=', cc))
    seen, res = set(), []
    for x in out:
        k = (x[0], x[1], x[2])
        if k not in seen:
            seen.add(k)
            res.append(x)
    return res


def replay(advance, cfg, names, hub, maxsteps=10 ** 8):
    """cfg: a structure whose counts at positions `names` (list of (path, var)) are replaced by Syms; advance(cfg)
    performs one macro step in place (or returns a new cfg); hub(cfg) tests (concretely) for the next hub.
    Returns (cfg, constraints, nsteps)."""
    del LOG[:]
    n = 0
    while True:
        cfg = advance(cfg)
        n += 1
        if hub(cfg) or n >= maxsteps:
            break
    return cfg, simplify(LOG), n


def holds(cons, env):
    for f, op, c in cons:
        x = f.ev(env)
        if op == '>=' and not x >= c:
            return False
        if op == '==' and not x == c:
            return False
        if op == 'mod' and not (x - c[0]) % c[1] == 0:
            return False
    return True


def iterate_constraints(cons, sub, k):
    """the constraints that the lap needs at the k-th repetition, as forms in the original variables:
    cons(f^k(x)), with f given by sub (var -> Form)"""
    cur = {v: Form(0, {v: 1}) for v in sub}
    for _ in range(k):
        cur = {v: sub[v].subst(cur) for v in sub}
    return [(f.subst(cur), op, c) for f, op, c in cons]
