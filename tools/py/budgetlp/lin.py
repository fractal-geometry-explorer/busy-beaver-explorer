"""Linear expressions over named variables, written as ordinary Python arithmetic.

    x, y = Lin.var('x'), Lin.var('y')
    e = 3*x - y + 4          # Lin({'x': 3, 'y': -1, 1: 4})
    c = e >= 2*y             # Cons: 3x - 3y + 2 >= 0

`parse('3*g + 4', names)` and `parse_cons('z >= 3*g + 13', names)` read the same from strings. Coefficients
are kept as Fractions. The constant term has key 1.
"""
from fractions import Fraction

ONE = 1


class Lin:
    __slots__ = ("c",)

    def __init__(self, c=None):
        self.c = {}
        if c:
            for k, v in c.items():
                v = Fraction(v)
                if v != 0:
                    self.c[k] = v

    @staticmethod
    def var(name):
        return Lin({name: 1})

    @staticmethod
    def const(v):
        return Lin({ONE: v})

    @staticmethod
    def lift(x):
        if isinstance(x, Lin):
            return x
        if isinstance(x, (int, Fraction)):
            return Lin.const(x)
        if isinstance(x, float) and x == int(x):
            return Lin.const(int(x))
        raise TypeError("not a linear expression: %r" % (x,))

    def __getitem__(self, k):
        return self.c.get(k, Fraction(0))

    def vars(self):
        return [k for k in self.c if k != ONE]

    def __add__(self, o):
        o = Lin.lift(o)
        d = dict(self.c)
        for k, v in o.c.items():
            d[k] = d.get(k, 0) + v
        return Lin(d)

    __radd__ = __add__

    def __neg__(self):
        return Lin({k: -v for k, v in self.c.items()})

    def __sub__(self, o):
        return self + (-Lin.lift(o))

    def __rsub__(self, o):
        return Lin.lift(o) - self

    def __mul__(self, o):
        if isinstance(o, Lin):
            if o.vars() and self.vars():
                raise TypeError("product of two non-constant expressions is not linear")
            if not o.vars():
                return self * o[ONE]
            return o * self[ONE]
        return Lin({k: v * Fraction(o) for k, v in self.c.items()})

    __rmul__ = __mul__

    def __truediv__(self, o):
        return self * (1 / Fraction(o))

    def __ge__(self, o):
        return Cons(self - o, ">=")

    def __le__(self, o):
        return Cons(Lin.lift(o) - self, ">=")

    def __gt__(self, o):  # integer strictness: a > b  <=>  a - b - 1 >= 0
        return Cons(self - o - 1, ">=")

    def __lt__(self, o):
        return Cons(Lin.lift(o) - self - 1, ">=")

    def eq(self, o):
        return Cons(self - o, "==")

    def subst(self, env):
        """Replace variables by Lin expressions (missing ones stay)."""
        out = Lin.const(self[ONE])
        for k, v in self.c.items():
            if k == ONE:
                continue
            out = out + (Lin.lift(env[k]) if k in env else Lin.var(k)) * v
        return out

    def value(self, env):
        s = self[ONE]
        for k, v in self.c.items():
            if k != ONE:
                s += v * Fraction(env[k])
        return s

    def __repr__(self):
        return "Lin(%s)" % fmt(self)

    def __hash__(self):
        return hash(tuple(sorted((str(k), v) for k, v in self.c.items())))


def fmt(e, order=None):
    """Readable form: '3*g - z + 4'."""
    keys = [k for k in (order or sorted(e.vars(), key=str)) if e[k] != 0]
    keys += [k for k in e.vars() if k not in keys]
    parts = []
    for k in keys:
        v = e[k]
        s = "-" if v < 0 else "+"
        a = abs(v)
        parts.append((s, ("%s" % k) if a == 1 else "%s*%s" % (a, k)))
    if e[ONE] != 0 or not parts:
        v = e[ONE]
        parts.append(("-" if v < 0 else "+", str(abs(v))))
    out = ""
    for i, (s, t) in enumerate(parts):
        if i == 0:
            out = ("-" if s == "-" else "") + t
        else:
            out += " %s %s" % (s, t)
    return out


class Cons:
    """expr >= 0 (sense '>=') or expr == 0 (sense '==')."""
    __slots__ = ("e", "sense")

    def __init__(self, e, sense):
        self.e, self.sense = Lin.lift(e), sense

    def rows(self):
        """As a list of '>= 0' expressions."""
        return [self.e] if self.sense == ">=" else [self.e, -self.e]

    def holds(self, env):
        v = self.e.value(env)
        return v >= 0 if self.sense == ">=" else v == 0

    def __repr__(self):
        return "%s %s 0" % (fmt(self.e), self.sense)


class _NS(dict):
    def __init__(self, names):
        super().__init__()
        for n in names:
            self[n] = Lin.var(n)

    def __missing__(self, k):
        raise NameError("unknown variable %r" % k)


def parse(s, names):
    if isinstance(s, (Lin, int, Fraction)):
        return Lin.lift(s)
    return Lin.lift(eval(s, {"__builtins__": {}}, _NS(names)))


def parse_cons(s, names):
    """'a >= b', 'a <= b', 'a > b', 'a < b' or 'a == b' (integer strictness for > and <)."""
    if isinstance(s, Cons):
        return s
    if "==" in s:
        l, r = s.split("==")
        return parse(l, names).eq(parse(r, names))
    v = eval(s, {"__builtins__": {}}, _NS(names))
    if not isinstance(v, Cons):
        raise ValueError("not a constraint: %r" % s)
    return v
