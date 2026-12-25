"""Block rules of 1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB with loops done in one jump.

A state is (q, L, R): state q and the lengths of the blocks of 1s left of the head (nearest first) and from the head
rightwards, every block followed by one 0; beyond the lists the tape is blank (empty blocks for ever).  The 47 base
rules are the cases of ../py/blockmap.py, proved in Lean for all block lengths (../lean/Blocks.lean, next_sound).
Everything else here is built from them:
  * a DERIVED rule is a chain of rules run on symbolic block lengths (derive);
  * a rule that takes a state to one of the same shape, and applies again, is repeated in one go (jump): its
    effect adds a fixed vector to the block lengths, so by induction it applies as long as its bounds hold.

    python3 rules.py table           the derived rules
    python3 rules.py check N         the jumps against ../py/blockmap.py along the first N base frames
    python3 rules.py emit            the base rules as C++ code (rules.inc, used by bmap.h)
    python3 rules.py f N0 N1         f(n), the size of the next single tape D [] [0 0 n], for N0 <= n <= N1
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'py')); sys.path.insert(0, os.path.join(HERE, '..', '..', 'F10-clusters', 'c2hunt'))
from blockmap import Map
from prover import E

ST = 'ABCDEF'
class Split(Exception): pass
def V(n, c=0): return E(c, {n: 1})
def simp(x): return x.c if isinstance(x, E) and x.const() else x
def ge(x, n):
    """Is x >= n?  For a symbolic x: True or False when it holds or fails for all values, else Split."""
    if isinstance(x, int): return x >= n
    d = x - n; lo = d.min()
    if lo is not None and lo >= 0: return True
    hi = (-d).min()
    if hi is not None and hi > 0: return False
    raise Split((x, n))
def eq(x, n): return ge(x, n) and not ge(x, n + 1)

class Rule:
    """pats: a pattern is (variable or None, constant): variable >= 0 plus the constant, or exactly the constant."""
    def __init__(s, name, q, L, R, q2, L2, R2): s.name, s.q, s.L, s.R, s.q2, s.L2, s.R2 = name, q, L, R, q2, L2, R2   # q2 None: halt
    def __repr__(s):
        p = lambda l: '[' + ' '.join(str(c) if v is None else v + ('+%d' % c if c else '') for v, c in l) + ' ..]'
        o = lambda l: '[' + ' '.join(map(repr, l)) + ' ..]'
        return '%-12s %s %s %s -> %s' % (s.name, ST[s.q], p(s.L), p(s.R), 'HALT' if s.q2 is None else ' '.join((ST[s.q2], o(s.L2), o(s.R2))))

def base_rules():
    out = []
    for i, lf in enumerate(Map().leaves):
        def side(r, v, w):
            if r[0] == 'eq': return [(None, r[1]), (w, 0)]
            if r[0] == 'ge': return [(v, r[1]), (w, 0)]
            return [(v, r[1])]
        lin = lambda x: E(x.k, dict(x.c))
        L = side(lf.rl, 'a', 'l'); R = side(lf.rr, 'b', 'r')
        if lf.halt: out.append(Rule('b%d' % i, lf.q, L[:1], R[:1], None, [], [])); continue
        L2 = [lin(x) for x in lf.lb] + [lin(lf.lc) + V('a' if lf.rl[0] == 'tr' else 'l')]
        R2 = [lin(x) for x in lf.rb] + [lin(lf.rc) + V('b' if lf.rr[0] == 'tr' else 'r')]
        out.append(Rule('b%d' % i, lf.q, L, R, lf.q2, L2, R2))
    return out

def trim(x):
    x = list(x)
    while x and x[-1] == 0: x.pop()
    return tuple(x)

def match(pats, xs, env, thr):
    for i, (v, c) in enumerate(pats):
        x = xs[i] if i < len(xs) else 0
        if v is None:
            if not eq(x, c): return False
            thr.append((i, None))
        else:
            if not ge(x, c): return False
            env[v] = simp(x - c); thr.append((i, c))
    return True

def val(e, env):
    s = e.c
    for v, k in e.v.items(): s = s + (env[v] if k == 1 else sum([env[v]] * k)) if not isinstance(env[v], int) else s + k * env[v]
    return simp(s)

def apply(r, s, thr=None):
    """The state after rule r, 'HALT', or None if r does not match s."""
    q, L, R = s
    if q != r.q: return None
    env = {}; tl = []; tr = []
    if not match(r.L, L, env, tl) or not match(r.R, R, env, tr): return None
    if thr is not None: thr[:] = [tl, tr]
    if r.q2 is None: return 'HALT'
    return (r.q2, trim([val(e, env) for e in r.L2] + list(L[len(r.L):])), trim([val(e, env) for e in r.R2] + list(R[len(r.R):])))

def jump(r, s):
    """Rule r applied to s as often as it applies: (state, count), or None."""
    t = apply(r, s)
    if t is None: return None
    if t == 'HALT' or r.q2 != r.q: return t, 1
    thr = []; u = apply(r, t, thr)
    if u is None or u == 'HALT': return t, 1
    if len(u[1]) != len(t[1]) or len(u[2]) != len(t[2]): return t, 1
    J = None
    for side in (0, 1):
        A, B = t[side + 1], u[side + 1]; th = dict(thr[side])
        for i in range(len(A)):
            d = simp(B[i] - A[i])
            if not isinstance(d, int): return t, 1
            if d == 0: continue
            if i not in th or th[i] is None: return t, 1            # behind the pattern or a fixed number: no loop
            if d > 0: continue
            x = simp(A[i] - th[i])                                  # room left above the bound
            if isinstance(x, int): j = x // -d
            elif d == -1: j = x
            else: raise Split((x, d))
            if J is None: J = j
            elif not (isinstance(J, int) and isinstance(j, int)): raise Split((J, j))
            else: J = min(J, j)
    if J is None: raise Exception('rule applies for ever', r, s)
    # t + j d for j = 0 .. J all match, so the rule applies J + 1 more times
    def at(k): return tuple(trim([simp(a + mul(simp(b - a), J + k)) for a, b in zip(t[i], u[i])]) for i in (1, 2))
    def mul(d, n): return d * n if isinstance(n, int) else E(d * n.c, {v: d * x for v, x in n.v.items()})
    v = (t[0],) + at(0); w = (t[0],) + at(1)
    assert apply(r, v) == w, (r, s, v, w)
    return w, J + 2

class Engine:
    def __init__(s): s.base = base_rules(); s.derived = []; s.index()
    def index(s): s.by = [[r for r in s.derived + s.base if r.q == q] for q in range(6)]
    def step(s, st):
        for r in s.by[st[0]]:
            x = jump(r, st)
            if x is not None: return x[0], x[1], r
        raise Exception('no rule', st)
    def derive(s, name, q, L, R, n):
        """Add the rule for n steps from (q, L, R), given as patterns; the lists behind the patterns are not touched."""
        S = lambda l: [c if v is None else V(v, c) for v, c in l]
        # marks behind the patterns: a symbolic block that no rule may look at
        E.LB = {}
        st = (q, tuple(S(L)) + (V('ZL', 1),), tuple(S(R)) + (V('ZR', 1),))
        for _ in range(n):
            st, _, r = s.step(st)
            assert st != 'HALT'
        assert repr(st[1][-1]) == repr(V('ZL', 1)) and repr(st[2][-1]) == repr(V('ZR', 1)), st
        r = Rule(name, q, L, R, st[0], [E.of(x) for x in st[1][:-1]], [E.of(x) for x in st[2][:-1]])
        s.derived.insert(0, r); s.index(); return r

def engine():
    e = Engine()
    e.derive('glide', 3, [('x', 1)], [(None, 0), (None, 0), ('m', 0)], 2)
    e.derive('bounce', 4, [('p', 0)], [('n', 8), (None, 0), ('m', 0)], 5)
    return e

def single(s): return s != 'HALT' and s[0] == 3 and not s[1] and len(s[2]) == 3 and s[2][:2] == (0, 0)
def f(e, n, limit=10**6):
    """The next single tape D [] [0 0 n'] after D [] [0 0 n]: (n', rules used); n' = 'HALT' if the machine halts."""
    s = (3, (), (0, 0, n))
    for i in range(limit):
        s, _, _ = e.step(s)
        if s == 'HALT': return 'HALT', i + 1
        if single(s): return s[2][2], i + 1
    return None, limit

def emit():
    """The base rules as C++ code for bmap.h: one if per rule, in the order of the table, by state."""
    e = Engine(); print('// generated by "python3 rules.py emit"; do not edit')
    def cond(p, x): return ('eq(%s, %d)' if p[0] is None else 'ge(%s, %d)') % (x, p[1]) if p[0] is None or p[1] else ''
    for q in range(6):
        print('case %d: // state %s' % (q, ST[q]))
        for r in e.by[q]:
            c = [x for x in [cond(r.L[0], 'l0'), cond(r.R[0], 'r0')] if x]
            print('    // ' + repr(r)); print('    if (%s) {' % (' && '.join(c) or 'true'), end='')
            if r.q2 is None: print(' s.q = HALT; return; }'); continue
            # a second pattern block is always a free variable: l1, r1
            use = {}
            for pats, n in ((r.L, 'l'), (r.R, 'r')):
                for i, (v, k) in enumerate(pats):
                    if v is not None: use[v] = '%s%d' % (n, i) if k == 0 else 'sub(%s%d, %d)' % (n, i, k)
            def ex(x):
                t = [use[v] for v, k in x.v.items() for _ in range(k)]
                if not t: return 'num(%d)' % x.c
                o = t[0]
                for y in t[1:]: o = 'add(%s, %s)' % (o, y)
                return 'sub(%s, %d)' % (o, -x.c) if x.c else o
            nl = len(r.L); nr = len(r.R)
            vals = [('u%d' % i, ex(x)) for i, x in enumerate(r.L2)] + [('w%d' % i, ex(x)) for i, x in enumerate(r.R2)]
            print(' N ' + ', '.join('%s = %s' % x for x in vals) + ';')
            for t, k, o, w in (('L', nl, r.L2, 'u'), ('R', nr, r.R2, 'w')):   # any Split must come before the lists change
                if o: print('        s.%s.chk(%d, {%s});' % (t, k, ', '.join('%s%d' % (w, i) for i in reversed(range(len(o))))))
            print('        s.L.pop(%d); s.R.pop(%d);' % (nl, nr), ' '.join('s.L.push(u%d);' % i for i in reversed(range(len(r.L2)))),
                  ' '.join('s.R.push(w%d);' % i for i in reversed(range(len(r.R2)))), 's.q = %d; return; }' % r.q2)
        print('    s.q = BAD; return;')

if __name__ == '__main__':
    c = sys.argv[1] if len(sys.argv) > 1 else ''
    if c == 'emit': emit()
    elif c == 'table':
        e = engine()
        for r in e.derived + e.base: print(r)
    elif c == 'f':
        e = engine()
        for n in range(int(sys.argv[2]), int(sys.argv[3]) + 1): print(n, *f(e, n, 20000)[:1])
    elif c == 'check':
        # every state the jumping engine passes is on the base run of ../py/blockmap.py
        mp = Map(); e = engine(); s = (0, (), ()); b = s; k = 0; N = int(sys.argv[2]); m = 0
        T = lambda x: (x[0], trim(x[1]), trim(x[2]))
        while k < N:
            s, _, _ = e.step(s); m += 1
            while T(b) != s or not k:
                b = mp.nxt(b)[0]; k += 1
                if k > N + 10**6: raise SystemExit('lost after %d jumps' % m)
        print(m, 'jumps met on', k, 'base frames')
    else: print(__doc__)
