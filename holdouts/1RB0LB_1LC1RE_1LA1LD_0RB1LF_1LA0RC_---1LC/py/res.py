"""Res: huge integers known only by residues and sizes (H2 level towers), with exact cancellation.

A value is  c + sum_i a_i * B_i  with exact ints a_i, c and *atoms* B_i.  An atom is a huge positive integer known
only by its residue r modulo M and its size lg (2^lg <= B < 2^(lg+1), approximately; sizes are used only to decide
comparisons whose sides differ by a factor of 2^MARGIN or more).  Because the atoms are kept apart, x - y is exact
whenever x and y were computed from the same atoms (e.g. a count before and after one more iteration), and the
residue of any value modulo any divisor of the atoms' moduli is exact.

Res subclasses int so that code which checks isinstance(x, int) accepts it; every operation is overridden, and an
operation whose result is not determined raises Undecided instead of guessing.  The int value underneath is 0 and
is never used: __index__/__int__ raise, so pow/range/format cannot silently read it.
"""
import itertools
import math

MARGIN = 3
_ids = itertools.count(1)


class Undecided(Exception):
    pass


class Atom:
    """a huge positive integer known by r = B mod M and size lg.  An atom can be *split* by a divisor o of M:
    B = o * child + (B mod o), with a fresh child atom; expressions are expanded to the leaves of these splits when
    they are combined, so that quotients stay linked to the values they were taken from."""
    __slots__ = ('id', 'r', 'M', 'lg', 'split')

    def __init__(self, r, M, lg):
        self.id = next(_ids)
        self.r = r % M
        self.M = M
        self.lg = lg
        self.split = None

    def do_split(self, o):
        if self.split is not None:
            raise Undecided('atom already split')
        if self.M % o:
            raise Undecided('residue modulus not divisible by %d' % o)
        rr = self.r % o
        child = Atom((self.r - rr) // o, self.M // o, self.lg - (o.bit_length() - 1))
        self.split = (o, child, rr)

    def __reduce__(self):
        return (_atom, (self.id, self.r, self.M, self.lg, self.split))


def _atom(i, r, M, lg, split=None):
    a = Atom.__new__(Atom)
    a.id, a.r, a.M, a.lg, a.split = i, r, M, lg, split
    return a


def _expand(terms, c):
    """replace split atoms by their children (recursively)"""
    if not any(b.split is not None for b in terms):
        return terms, c
    out = {}
    stack = list(terms.items())
    while stack:
        b, a = stack.pop()
        if b.split is None:
            out[b] = out.get(b, 0) + a
        else:
            o, ch, rr = b.split
            c += a * rr
            stack.append((ch, a * o))
    return out, c


def _mk(terms, c):
    """terms: dict atom -> coefficient (nonzero); returns an int when no atom is left"""
    terms, c = _expand(terms, c)
    terms = {b: a for b, a in terms.items() if a}
    if not terms:
        return c
    o = int.__new__(Res, 0)
    o.t = terms
    o.c = c
    return o


class Res(int):
    # -- construction
    @staticmethod
    def of(v, M):
        """a fresh atom standing for the exact positive int v"""
        return _mk({Atom(v, M, v.bit_length() - 1): 1}, 0)

    @staticmethod
    def atom(r, M, lg):
        return _mk({Atom(r, M, lg): 1}, 0)

    # -- size and residues
    def lead(self):
        """(lg, sign) of the dominating term, or raise"""
        best = None
        for b, a in self.t.items():
            lg = b.lg + abs(a).bit_length() - 1
            if best is None or lg > best[0]:
                best = (lg, 1 if a > 0 else -1, b)
        for b, a in self.t.items():
            if b is best[2]:
                continue
            lg = b.lg + abs(a).bit_length() - 1
            if lg >= best[0] - MARGIN - 1:
                raise Undecided('two huge terms of similar size')
        if abs(self.c).bit_length() >= best[0] - MARGIN:
            raise Undecided('exact constant of similar size as a huge term')
        return best[0], best[1]

    @property
    def lg(self):
        return self.lead()[0]

    @property
    def M(self):
        g = 0
        for b in self.t:
            g = math.gcd(g, b.M)
        return g

    @property
    def r(self):
        M = self.M
        return (self.c + sum(a * b.r for b, a in self.t.items())) % M

    def sign(self):
        return self.lead()[1]

    # -- arithmetic
    def __add__(self, o):
        if isinstance(o, Res):
            t = dict(self.t)
            for b, a in o.t.items():
                t[b] = t.get(b, 0) + a
            return _mk(t, self.c + o.c)
        if type(o) is not int:
            return NotImplemented
        return _mk(self.t, self.c + o)

    __radd__ = __add__

    def __neg__(self):
        return _mk({b: -a for b, a in self.t.items()}, -self.c)

    def __pos__(self):
        return self

    def __sub__(self, o):
        if isinstance(o, Res) or type(o) is int:
            return self + (-o)
        return NotImplemented

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if isinstance(o, Res):
            raise Undecided('product of two huge values')
        if type(o) is not int:
            return NotImplemented
        if o == 0:
            return 0
        return _mk({b: a * o for b, a in self.t.items()}, self.c * o)

    __rmul__ = __mul__

    def _split_for(self, o):
        """expanded (terms, c) of self with every coefficient divisible by o, splitting atoms as needed"""
        t, c = _expand(self.t, self.c)
        for b, a in list(t.items()):
            if a % o:
                b.do_split(o)
        return _expand(t, c)

    def __floordiv__(self, o):
        if isinstance(o, Res) or type(o) is not int or o <= 0:
            raise Undecided('division by a huge or non-positive value')
        t, c = self._split_for(o)
        if any(a % o for a in t.values()):
            raise Undecided('split did not make the coefficients divisible')
        return _mk({b: a // o for b, a in t.items()}, c // o)

    def __mod__(self, o):
        if isinstance(o, Res) or type(o) is not int or o <= 0:
            raise Undecided('mod by a huge or non-positive value')
        t, c = _expand(self.t, self.c)
        if all(a % o == 0 for a in t.values()):
            return c % o
        if self.M % o:
            raise Undecided('residue modulus not divisible by %d' % o)
        return self.r % o

    def __divmod__(self, o):
        return (self // o, self % o)

    def __truediv__(self, o):
        raise Undecided('true division')

    __rtruediv__ = __rfloordiv__ = __rmod__ = __rdivmod__ = __truediv__

    def __pow__(self, *a):
        raise Undecided('power of a huge value')

    __rpow__ = __pow__

    def __abs__(self):
        return self if self.sign() > 0 else -self

    # -- comparisons
    def _cmp(self, o):
        d = self - o
        if type(d) is int:
            return (d > 0) - (d < 0)
        return d.sign()

    def __lt__(self, o):
        return self._cmp(o) < 0

    def __le__(self, o):
        return self._cmp(o) <= 0

    def __gt__(self, o):
        return self._cmp(o) > 0

    def __ge__(self, o):
        return self._cmp(o) >= 0

    def __eq__(self, o):
        if not isinstance(o, int):
            return False
        return self._cmp(o) == 0

    def __ne__(self, o):
        return not self.__eq__(o)

    def __hash__(self):
        return hash((frozenset((b.id, a) for b, a in self.t.items()), self.c))

    def __bool__(self):
        return True

    def bit_length(self):
        return self.lg + 1

    def __index__(self):
        raise Undecided('a huge value used as an exact index')

    def __int__(self):
        raise Undecided('a huge value converted to an exact int')

    def __float__(self):
        raise Undecided('a huge value converted to float')

    def __repr__(self):
        return 'Res(%s)' % ' + '.join(['%d*B%d[2^%d]' % (a, b.id, b.lg) for b, a in self.t.items()] + [str(self.c)])

    __str__ = __repr__

    def __format__(self, spec):
        return repr(self)

    def __reduce__(self):
        return (_mk, (self.t, self.c))


def default_modulus():
    return 2 ** 3000 * 3 ** 1500 * 5 ** 400 * 7 ** 200 * 11 ** 50 * 13 ** 50
