"""Compact big numbers. The tapes of this machine hold hundreds of thousands of run lengths of the form 2^e + d with
a small d (staircase gaps 2*4^j - 2, trail gaps 2^k + small): as plain integers they need n^2/4 bytes for a staircase
of n steps. SP stores s*2^e + d (s = +1 or -1, |d| < 2^(e-1), d an integer or again an SP) and behaves like an integer:
the common steps (adding a small number, halving, doubling, parity, comparing sizes) work on the compact form, every
other operation computes with the plain integer and packs the result again. pack() is the only way in."""
SMALL = 512            # numbers below 2^SMALL stay plain integers
GAIN = 128             # pack only when d is at least GAIN bits shorter than the number
def sgn(x): return x.s if isinstance(x, SP) else (x > 0) - (x < 0)
def blen(x): return x.bit_length()
def mk(s, e, d):
    """s*2^e + d as SP if it keeps the shape, else through the plain integer"""
    if e >= SMALL and blen(d) <= e - 2: return SP(s, e, d)
    return pack((s << e) + int(d))
def pack(v):
    if isinstance(v, SP) or not isinstance(v, int) or isinstance(v, bool): return v
    n = v.bit_length()
    if n < SMALL: return v
    s = 1 if v > 0 else -1; a = v if s > 0 else -v
    d = a - (1 << (n - 1)); e = n - 1
    if d.bit_length() > n - 2: d = a - (1 << n); e = n          # the upper half of the octave: nearer to 2^n
    if d.bit_length() > n - GAIN: return v
    return SP(s, e, pack(d if s > 0 else -d))
class SP:
    __slots__ = ('s', 'e', 'd')
    def __init__(self, s, e, d): self.s = s; self.e = e; self.d = d
    def __reduce__(self): return (SP, (self.s, self.e, self.d))
    def __int__(self): return (self.s << self.e) + int(self.d)
    __index__ = __int__
    def __bool__(self): return True
    def bit_length(self): return self.e + 1 if sgn(self.d) * self.s >= 0 else self.e
    def __repr__(self): return 'SP(%+d*2^%d%s)' % (self.s, self.e, '' if self.d == 0 else ' + %r' % (self.d if blen(self.d) < 200 else '[%d bits]' % blen(self.d),))
    __str__ = __repr__
    def __format__(self, f): return format(int(self), f)
    def __hash__(self): return hash(int(self))
    def __neg__(self): return SP(-self.s, self.e, -self.d)
    def __pos__(self): return self
    def __abs__(self): return self if self.s > 0 else -self
    # ---- comparisons
    def _cmp(self, o):
        if not isinstance(o, (int, SP)): return None
        so = sgn(o)
        if self.s != so: return 1 if self.s > so else -1
        la, lb = self.bit_length(), blen(o)
        if la != lb: return self.s if la > lb else -self.s
        if isinstance(o, SP) and o.e == self.e:           # same leading power: the offsets decide
            a, b = self.d, o.d
            if isinstance(a, SP): c = a._cmp(b)
            elif isinstance(b, SP): c = -b._cmp(a)
            else: c = (a > b) - (a < b)
            return c
        a, b = int(self), int(o); return (a > b) - (a < b)
    def __eq__(self, o):
        c = self._cmp(o); return NotImplemented if c is None else c == 0
    def __ne__(self, o):
        c = self._cmp(o); return NotImplemented if c is None else c != 0
    def __lt__(self, o):
        c = self._cmp(o); return NotImplemented if c is None else c < 0
    def __le__(self, o):
        c = self._cmp(o); return NotImplemented if c is None else c <= 0
    def __gt__(self, o):
        c = self._cmp(o); return NotImplemented if c is None else c > 0
    def __ge__(self, o):
        c = self._cmp(o); return NotImplemented if c is None else c >= 0
    # ---- arithmetic
    def __add__(self, o):
        if isinstance(o, int) and not isinstance(o, SP):
            if o.bit_length() <= self.e - GAIN // 2 and blen(self.d) <= self.e - GAIN // 2: return mk(self.s, self.e, self.d + o)
            return (self.s << self.e) + int(self.d) + o       # a plain integer: whoever stores it packs it
        if isinstance(o, SP): return (self.s << self.e) + int(self.d) + int(o)
        return NotImplemented
    __radd__ = __add__
    def __sub__(self, o):
        if isinstance(o, (int, SP)): return self + (-o)
        return NotImplemented
    def __rsub__(self, o):
        if isinstance(o, (int, SP)): return (-self) + o
        return NotImplemented
    def __mul__(self, o):
        if isinstance(o, int) and not isinstance(o, SP):
            if o == 0: return 0
            if o > 0 and o & (o - 1) == 0: j = o.bit_length() - 1; return SP(self.s, self.e + j, self.d * o)
            return pack(int(self) * o)
        if isinstance(o, SP): return pack(int(self) * int(o))
        return NotImplemented
    __rmul__ = __mul__
    def __floordiv__(self, o):
        if isinstance(o, int) and not isinstance(o, SP) and o > 0 and o & (o - 1) == 0:
            j = o.bit_length() - 1; return mk(self.s, self.e - j, self.d // o)       # 2^e is divisible: the floor falls on d
        if isinstance(o, (int, SP)): return pack(int(self) // int(o))
        return NotImplemented
    def __rfloordiv__(self, o):
        if isinstance(o, (int, SP)): return pack(int(o) // int(self))
        return NotImplemented
    def __mod__(self, o):
        if isinstance(o, int) and not isinstance(o, SP) and 0 < o < (1 << 62): return (self.s * pow(2, self.e, o) + self.d % o) % o
        if isinstance(o, (int, SP)): return pack(int(self) % int(o))
        return NotImplemented
    def __rmod__(self, o):
        if isinstance(o, (int, SP)): return pack(int(o) % int(self))
        return NotImplemented

def terms(x, shift, out):
    """append x * 2^shift to out as (shift, small value) pairs"""
    while isinstance(x, SP): out.append((shift + x.e, x.s)); x = x.d
    if x: out.append((shift, x))
def sum_shifted(pairs, W=1 << 16):
    """sum of value << shift over the pairs: buckets of W bits, then joined by halves (shifts and additions only)"""
    b = {}; big = []
    for sh, val in pairs:
        if val.bit_length() > 4 * W: big.append(val << sh); continue      # a huge value: added once at the end, not
        k = sh // W; b[k] = b.get(k, 0) + (val << (sh % W))              # dragged through every addition of its bucket
    if not b: return sum(big)
    ks = sorted(b)
    def f(lo, hi):
        if hi - lo == 1: return b[ks[lo]]
        mid = (lo + hi) // 2
        return f(lo, mid) + (f(mid, hi) << ((ks[mid] - ks[lo]) * W))
    return (f(0, len(ks)) << (ks[0] * W)) + sum(big)
class Shared(list):
    """a run [symbol, length] with a small length, one object for all its occurrences (a tape of a large merge has
    tens of millions of them); equal to the plain list, and any change of it raises"""
    __slots__=()
    def _ro(self,*a,**k): raise TypeError('a shared run is read-only: copy it with list()')
    def __reduce__(s): return (list,(tuple(s),))          # pickles as a plain list
    __setitem__=__delitem__=__iadd__=__imul__=append=extend=insert=pop=remove=sort=reverse=clear=_ro
_SH={}
_SE=[]; _SEMAX=1<<28
def run(a,b):
    """the run [a,b]: one shared read-only object for a small length, and for a length below 2^256 that is among the
    first million seen, compact numbers included (the staircases repeat the same gaps); a fresh list otherwise"""
    if type(b) is int and 0<=b and (b<4096 or b.bit_length()<=256):
        r=_SH.get((a,b))
        if r is None:
            if b>=4096 and len(_SH)>=1000000: return [a,b]
            r=_SH[(a,b)]=Shared((a,b))
        return r
    if type(b) is SP and a==0 and b.s==1 and b.d==-2 and b.e<_SEMAX:      # the staircase gap 2^e - 2: a table by e
        if b.e>=len(_SE): _SE.extend([None]*(b.e+1-len(_SE)))
        r=_SE[b.e]
        if r is None: r=_SE[b.e]=Shared((a,b))
        return r
    if type(b) is SP and -4096<b.d<4096*4096:       # a staircase gap 2^e - small: the same ones come back in every staircase
        k=(a,b.s,b.e,b.d); r=_SH.get(k)
        if r is None:
            if len(_SH)>=1000000: return [a,b]
            r=_SH[k]=Shared((a,b))
        return r
    return [a,b]
