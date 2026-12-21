"""Symbolic run lengths for sweeps.Sim: counts are affine forms in variables that stand for large numbers.
A parity (or residue) that depends on a variable raises Split; the driver then substitutes v = P*v' + r."""
import sys
sys.path.insert(0, '.')


class Split(Exception):
    def __init__(self, var, P):
        self.var, self.P = var, P


ASSUME = []
CONS = []      # Lin forms assumed > 0 (besides: every variable is large)
_SAMPLES = {}


def samples(vs):
    import random
    vs = set(vs)
    for c in CONS:
        if isinstance(c, Lin):
            vs |= set(c.c)
    key = (tuple(sorted(vs)), tuple(str(c) for c in CONS))
    if key in _SAMPLES:
        return _SAMPLES[key]
    rnd = random.Random(1)
    pts = []
    tries = 0
    while len(pts) < 60 and tries < 20000:
        tries += 1
        pt = {v: rnd.choice([rnd.randint(10**3, 10**4), rnd.randint(10**4, 10**6), rnd.randint(10**6, 10**9)]) for v in vs}
        if all(c.ev(pt) > 0 for c in CONS if isinstance(c, Lin)):
            pts.append(pt)
    _SAMPLES[key] = pts
    return pts


class Lin:
    __slots__ = ('c', 'k')

    def __init__(self, c=None, k=0):
        self.c = {v: a for v, a in (c or {}).items() if a}
        self.k = k

    @staticmethod
    def var(v):
        return Lin({v: 1}, 0)

    def const(self):
        return not self.c

    def _co(o):
        return o if isinstance(o, Lin) else Lin({}, o)

    def __add__(s, o):
        o = Lin._co(o)
        c = dict(s.c)
        for v, a in o.c.items():
            c[v] = c.get(v, 0) + a
        return Lin(c, s.k + o.k).simp()
    __radd__ = __add__

    def __neg__(s):
        return Lin({v: -a for v, a in s.c.items()}, -s.k)

    def __sub__(s, o):
        return s + (-Lin._co(o))

    def __rsub__(s, o):
        return Lin._co(o) - s

    def __mul__(s, o):
        if isinstance(o, Lin):
            if o.const():
                o = o.k
            elif s.const():
                return o * s.k
            else:
                raise TypeError('nonlinear')
        return Lin({v: a * o for v, a in s.c.items()}, s.k * o).simp()
    __rmul__ = __mul__

    def simp(s):
        return s.k if not s.c else s

    def __floordiv__(s, P):
        for v, a in s.c.items():
            if a % P:
                raise Split(v, P)
        return Lin({v: a // P for v, a in s.c.items()}, s.k // P).simp()

    def __mod__(s, P):
        for v, a in s.c.items():
            if a % P:
                raise Split(v, P)
        return s.k % P

    def sign(s):
        # generic: variables are large; otherwise decided by sampling points that satisfy the constraints
        if all(a > 0 for a in s.c.values()):
            return 1
        if all(a < 0 for a in s.c.values()):
            return -1
        sg = set()
        for pt in samples(set(s.c)):
            v = s.ev(pt)
            sg.add((v > 0) - (v < 0))
        if len(sg) == 1 and 0 not in sg:
            return sg.pop()
        raise Split(None, 0)   # undecided comparison

    def ev(s, pt):
        return s.k + sum(a * pt[v] for v, a in s.c.items())

    def cmp(s, o):
        d = s - o
        if not isinstance(d, Lin):
            return (d > 0) - (d < 0)
        r = d.sign()
        ASSUME.append((d, r))
        return r

    def __lt__(s, o): return s.cmp(o) < 0
    def __le__(s, o): return s.cmp(o) <= 0
    def __gt__(s, o): return s.cmp(o) > 0
    def __ge__(s, o): return s.cmp(o) >= 0

    def __eq__(s, o):
        if isinstance(o, Lin):
            return s.c == o.c and s.k == o.k
        return False if s.c else s.k == o

    def __ne__(s, o): return not s.__eq__(o)
    def __bool__(s): return True
    def __hash__(s): return hash((tuple(sorted(s.c.items())), s.k))

    def __str__(s):
        t = ' + '.join((f'{a}{v}' if a != 1 else v) for v, a in sorted(s.c.items()))
        t = t.replace('+ -', '- ')
        if s.k:
            t += (f' + {s.k}' if s.k > 0 else f' - {-s.k}')
        return '(' + t + ')'
    __repr__ = __str__

    def subst(s, v, P, r, nv):
        a = s.c.get(v, 0)
        c = dict(s.c)
        c.pop(v, None)
        if a:
            c[nv] = c.get(nv, 0) + a * P
        return Lin(c, s.k + a * r).simp()


from sweeps import Sim, show, norm, parse_gaps


def parse_sym(word):
    """gap word with symbolic counts: '1^a 2 1^b+3 2' (counts: int, var, or var+int / var-int)."""
    out = []
    for tok in word.split():
        g, c = (tok.split('^') + ['1'])[:2]
        if c.lstrip('-').isdigit():
            cnt = int(c)
        else:
            import re
            m = re.fullmatch(r'(\d*)([a-z]\w*)([+-]\d+)?', c)
            cnt = Lin({m.group(2): int(m.group(1) or 1)}, int(m.group(3) or 0))
        out.append([(int(g),), cnt])
    return out


def subst_runs(runs, v, P, r):
    return [[w, (c.subst(v, P, r, v) if isinstance(c, Lin) else c)] for w, c in runs]


def one_cycle(stack, queue, stop='frame', maxmoves=100000):
    """From a frame (L->R turn, state E, window 10): run to the next frame.  Returns a list of
    (case, result) with case a list of substitutions."""
    todo = [([], stack, queue)]
    res = []
    while todo:
        case, st, qu = todo.pop()
        s = Sim()
        s.side = {'L': [list(x) for x in st], 'R': [list(x) for x in qu]}
        s.d, s.q, s.w = 'R', 'E', (1, 0)
        del ASSUME[:]
        try:
            out = None
            for _ in range(maxmoves):
                r = s.move()
                if r == 'halt':
                    out = ('HALT',)
                    break
                if r == 'turn' and s.d == 'L':
                    R = s.side['R']
                    if not (len(R) == 1 and R[0][0] == (0,) and R[0][1] == 1):
                        out = ('BOUNCE', show(s.side['L']), show(R))
                        break
                if r == 'turn' and s.d == 'R':
                    ev = len(s.side['L']) == 1 and s.side['L'][0][0] == (0,) and s.side['L'][0][1] == 1
                    out = ('EVENT' if ev else 'FRAME', norm(s.side['L']), norm(s.side['R']))
                    break
            res.append((case, out, list(ASSUME)))
        except Split as e:
            if e.var is None:
                res.append((case, ('UNDECIDED',), list(ASSUME)))
                continue
            for r in range(e.P):
                todo.append((case + [(e.var, e.P, r)], subst_runs(st, e.var, e.P, r), subst_runs(qu, e.var, e.P, r)))
    return res


def fmt_case(case):
    return ', '.join(f'{v}->{P}{v}+{r}' for v, P, r in case) or 'all'


if __name__ == '__main__':
    for case, out, ass in one_cycle(parse_sym(sys.argv[1]), parse_sym(sys.argv[2])):
        if out[0] in ('FRAME', 'EVENT'):
            print(fmt_case(case), '|', out[0], show(out[1])[:150], '|', show(out[2])[:200])
        else:
            print(fmt_case(case), '|', *out)
