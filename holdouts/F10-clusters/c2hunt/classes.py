"""Run model.py symbolically on residue classes of n.

For n = r + 2^k t (all t >= 1 at once) every block length is c0 + c1 t.  A rule needs the parity of a block; if
c1 is even the parity is the same for all t and the run goes on, otherwise the class is split in two.  A class
that reaches a single tape gives f(n) = n + 3j for all its members, as a derivation from the rules of model.py.

    python3 classes.py DEPTH        split down to classes mod 2^DEPTH; print the share and j of the decided ones
    python3 classes.py DEPTH list   also print every decided class
"""
import sys, collections, model

class Split(Exception): pass

class Aff(int):
    """c0 + c1 t for every integer t >= 1 (c1 > 0), or the constant c0 (c1 = 0)."""
    def __new__(cls, c0, c1=0):
        if c1 == 0: return int(c0)
        if c1 < 0: raise Split('negative slope')
        o = int.__new__(cls, c0); o.c0 = c0; o.c1 = c1; return o
    @staticmethod
    def parts(x): return (x.c0, x.c1) if isinstance(x, Aff) else (int(x), 0)
    def __add__(s, o): a, b = Aff.parts(o); return Aff(s.c0 + a, s.c1 + b)
    __radd__ = __add__
    def __sub__(s, o): a, b = Aff.parts(o); return Aff(s.c0 - a, s.c1 - b)
    def __rsub__(s, o): a, b = Aff.parts(o); return Aff(a - s.c0, b - s.c1)
    def __mul__(s, o):
        if isinstance(o, Aff): raise Split('product')
        return Aff(s.c0 * o, s.c1 * o)
    __rmul__ = __mul__
    def __floordiv__(s, o):
        if o != 2 or s.c1 % 2: raise Split('parity')
        return Aff(s.c0 // 2, s.c1 // 2)
    def __mod__(s, o):
        if o != 2 or s.c1 % 2: raise Split('parity')
        return s.c0 % 2
    def lo(s): return s.c0 + s.c1
    def __eq__(s, o):
        if isinstance(o, Aff): 
            if (s.c0, s.c1) == (o.c0, o.c1): return True
            raise Split('compare two')
        if not isinstance(o, int): return False
        if o < s.lo(): return False
        raise Split('equal')
    def __ne__(s, o): return not s.__eq__(o)
    def __lt__(s, o):
        if isinstance(o, Aff): raise Split('compare two')
        if s.lo() >= o: return False
        raise Split('less')
    def __ge__(s, o): return not s.__lt__(o)
    def __bool__(s): return s != 0
    def __hash__(s): return hash((s.c0, s.c1))
    def __repr__(s): return '%d+%dt' % (s.c0, s.c1)

def run(r, k, maxsteps=100000):
    """j if the class n = r + 2^k t returns to n + 3j for every t >= 1; 'HALT'; or None if it must be split."""
    s = ('EV2', [Aff(r - 1, 1 << k)])
    try:
        for _ in range(maxsteps):
            s = model.step(s)
            if s[0] == 'HALT': return 'HALT'
            if s[0] == 'EV2' and len(s[1]) == 1:
                c0, c1 = Aff.parts(s[1][0])
                assert c1 == 1 << k and (c0 + 1 - r) % 3 == 0, (r, k, s)
                return (c0 + 1 - r) // 3
    except Split: return None
    raise RuntimeError('long')

if __name__ == '__main__':
    D = int(sys.argv[1]); show = len(sys.argv) > 2
    todo = [(0, 1), (1, 1)]; byj = collections.Counter(); left = {}
    from fractions import Fraction as F
    done = F(0)
    for k in range(1, D + 1):
        nxt = []
        for r, kk in todo:
            j = run(r, k)
            if j is None: nxt += [(r, k + 1), (r + (1 << k), k + 1)]
            else:
                byj[j] += F(1, 1 << k); done += F(1, 1 << k)
                if show: print('n = %d mod 2^%d (n > %d): f(n) = n + %s' % (r, k, r + (1 << k) - 1, 3 * j if j != 'HALT' else j))
        left[k] = len(nxt) // 2
        print('mod 2^%d: %d classes undecided, share %.5f%%' % (k, left[k], 100 * float(1 - done)))
        todo = nxt
    for j, v in sorted(byj.items(), key=lambda x: str(x[0])): print('j = %s: share %s = %.6f' % (j, v, float(v)))
