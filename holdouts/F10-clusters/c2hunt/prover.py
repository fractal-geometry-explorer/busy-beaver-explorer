"""Symbolic runner for 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---: proves that one configuration reaches another
for ALL values of the block lengths in it.

A tape is a row of pieces: literal bits, or a block w^c of a 2-bit word w repeated c times, where c is a linear
expression in named variables (each with a lower bound).  The machine is run step by step, exactly.  Two things
are done to blocks, both valid for every value of the variables:
  * crossing: if the head enters one copy of w from a side in state q and leaves it on the other side in the same
    state q with the copy turned into w', then it crosses w^c the same way and leaves w'^c (induction on c);
  * carried crossing: the same with a few cells of pattern that travel with the head (see Cfg.carry);
  * peeling: otherwise one copy is taken off the block as literal bits (only if c >= 1 follows from the bounds).
Outside the pieces the tape is blank, or a WALL: cells the proof may not look at, so that a statement proved with a
wall holds whatever is behind it.  reach(start, goal) runs until the configuration equals goal (same pieces after
normalising, same head cell, same state) and returns the number of rule applications, or raises Fail.
"""
M = "1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---"
T = {}
for q, part in enumerate(M.split('_')):
    for b in (0, 1):
        t = part[3*b:3*b+3]
        T[q, b] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)

class Fail(Exception): pass

class E:
    """Linear expression: const + sum coef * var.  LB[var] is the assumed lower bound of var (default 0)."""
    LB = {}
    def __init__(s, c=0, v=None): s.c = c; s.v = {k: x for k, x in (v or {}).items() if x}
    @staticmethod
    def of(x): return x if isinstance(x, E) else E(x)
    def __add__(s, o):
        o = E.of(o); v = dict(s.v)
        for k, x in o.v.items(): v[k] = v.get(k, 0) + x
        return E(s.c + o.c, v)
    __radd__ = __add__
    def __neg__(s): return E(-s.c, {k: -x for k, x in s.v.items()})
    def __sub__(s, o): return s + (-E.of(o))
    def __rsub__(s, o): return E.of(o) + (-s)
    def const(s): return not s.v
    def min(s):
        if any(x < 0 for x in s.v.values()): return None
        return s.c + sum(x * E.LB.get(k, 0) for k, x in s.v.items())
    def key(s): return (s.c, tuple(sorted(s.v.items())))
    def __eq__(s, o): return isinstance(o, (E, int)) and s.key() == E.of(o).key()
    def __hash__(s): return hash(s.key())
    def __repr__(s):
        t = ''.join('%+d%s' % (x, k) if x != 1 else '+' + k for k, x in sorted(s.v.items()))
        return (str(s.c) if s.c or not t else '') + (t if s.c else t.lstrip('+'))
def var(name, lb=0): E.LB[name] = lb; return E(0, {name: 1})

_shift = {}
def shift(q, w, d):
    """w' if the head, entering the word w from the left (d = 1) or the right (d = -1) in state q, leaves it on the
    other side in state q; else None."""
    k = (q, w, d)
    if k not in _shift:
        c = [int(x) for x in w]; p = 0 if d == 1 else len(c) - 1; s = q; r = None
        for _ in range(200):
            t = T[s, c[p]]
            if t is None: break
            c[p], mv, s = t[0], t[1], t[2]; p += mv
            if p < 0 or p >= len(c):
                if (p >= len(c)) == (d == 1) and s == q: r = ''.join(map(str, c))
                break
        _shift[k] = r
    return _shift[k]

class Cfg:
    """left pieces, head state, right pieces (the head is on the first cell of the right pieces); ends 'blank'/'wall'."""
    def __init__(s, left, q, right, lend='blank', rend='blank'):
        s.L = []; s.R = []; s.q = q; s.lend = lend; s.rend = rend
        for p in left: s.pushL(p)
        for p in reversed(right): s.pushR(p)
    def pushL(s, p):
        if isinstance(p, str):
            if not p: return
            if s.L and isinstance(s.L[-1], str): s.L[-1] += p
            else: s.L.append(p)
        else:
            w, c = p; c = E.of(c)
            if c.const():
                if c.c < 0: raise Fail('negative block')
                s.pushL(w * c.c); return
            if s.L and not isinstance(s.L[-1], str) and s.L[-1][0] == w: s.L[-1] = (w, s.L[-1][1] + c)
            else: s.L.append((w, c))
    def pushR(s, p):
        if isinstance(p, str):
            if not p: return
            if s.R and isinstance(s.R[-1], str): s.R[-1] = p + s.R[-1]
            else: s.R.append(p)
        else:
            w, c = p; c = E.of(c)
            if c.const():
                if c.c < 0: raise Fail('negative block')
                s.pushR(w * c.c); return
            if s.R and not isinstance(s.R[-1], str) and s.R[-1][0] == w: s.R[-1] = (w, s.R[-1][1] + c)
            else: s.R.append((w, c))
    def peel(s, c):
        m = c.min()
        if m is None or m < 1: raise Fail('cannot peel a block of length %r: add an assumption' % c)
    # -- carried-pattern crossing ---------------------------------------------------------------------------------
    # When the head must peel a copy of w off a block for the second time in the same state, and between the two
    # peels it only looked at that copy and at the a cells next to the block, and those a cells hold the same bits
    # again, then every further copy is treated the same way: w^c turns into o^c behind the a cells (induction on c).
    def litL(s, n):
        out = ''
        for p in reversed(s.L):
            if not isinstance(p, str): break
            out = p + out
            if len(out) >= n: break
        return out[-n:] if n else ''
    def litR(s, n):
        out = ''
        for p in reversed(s.R):
            if not isinstance(p, str): break
            out += p
            if len(out) >= n: break
        return out[:n]
    def dropL(s, n):
        while n:
            p = s.L.pop(); k = min(n, len(p)); n -= k
            if p[:-k]: s.L.append(p[:-k])
    def dropR(s, n):
        while n:
            p = s.R.pop(); k = min(n, len(p)); n -= k
            if p[k:]: s.R.append(p[k:])
    def carry(s, side, w, c):
        """Called when a copy of w must be peeled (side 1: block on the right).  True if the block was crossed."""
        ev = getattr(s, 'ev', None)
        if ev is None: ev = s.ev = {}
        k = (side, s.q, w); old = ev.get(k); lw = len(w); W = 60
        if old is not None:
            a = (old['p'] - old['lo']) if side == 1 else (old['hi'] - old['p'] + 1)
            moved = (s.pos - old['p']) if side == 1 else (old['p'] - s.pos)
            if moved == lw and a <= len(old['ctx']):
                if side == 1:
                    t = s.litL(a + lw)
                    if len(t) == a + lw and t[lw:] == (old['ctx'][-a:] if a else ''):
                        s.dropL(a); o = t[:lw]; s.pushL((o, c)); s.pushL(t[lw:]); s.ev = {}; s.ncarry = getattr(s, 'ncarry', 0) + 1
                        s.pos = None; return True
                else:
                    t = s.litR(a + lw)
                    if len(t) == a + lw and t[:a] == old['ctx'][:a]:
                        s.dropR(a); o = t[a:]; s.pushR((o, c)); s.pushR(t[:a]); s.ev = {}; s.ncarry = getattr(s, 'ncarry', 0) + 1
                        s.pos = None; return True
        ev[k] = {'p': s.pos, 'lo': s.pos, 'hi': s.pos, 'ctx': s.litL(W) if side == 1 else s.litR(W)}
        return False
    def track(s):
        if getattr(s, 'pos', None) is None: s.pos = 0; s.ev = {}
        for e in getattr(s, 'ev', {}).values():
            if s.pos < e['lo']: e['lo'] = s.pos
            if s.pos > e['hi']: e['hi'] = s.pos
    def step(s):
        """One machine step (plus crossings).  Returns False on a halt."""
        s.track()
        if not s.R:
            if s.rend != 'blank': raise Fail('head at the right wall')
            s.R.append('0')
        if not isinstance(s.R[-1], str):
            w, c = s.R.pop()
            if s.carry(1, w, c): return True
            s.peel(c); s.pushR((w, c - 1)); s.pushR(w)
        top = s.R.pop(); t = T[s.q, int(top[0])]
        if t is None: s.R.append(top); return False
        wr, mv, s.q = t; rest = top[1:]
        if mv == 1:
            if rest: s.R.append(rest)
            s.pushL(str(wr)); s.pos += 1
            while s.R and not isinstance(s.R[-1], str):
                w2 = shift(s.q, s.R[-1][0], 1)
                if w2 is None: break
                s.pushL((w2, s.R.pop()[1])); s.pos = None; s.track()
        else:
            s.R.append(str(wr) + rest)
            while True:
                if not s.L:
                    if s.lend != 'blank': raise Fail('head at the left wall')
                    s.pushR('0'); s.pos -= 1; break
                top = s.L[-1]
                if isinstance(top, str):
                    s.L.pop()
                    if top[:-1]: s.L.append(top[:-1])
                    s.pushR(top[-1]); s.pos -= 1; break
                w2 = shift(s.q, top[0], -1)
                if w2 is not None: s.L.pop(); s.pushR((w2, top[1])); s.pos = None; s.track(); continue
                s.L.pop()
                if s.carry(-1, top[0], top[1]): s.track(); continue
                s.peel(top[1]); s.pushL((top[0], top[1] - 1)); s.pushL(top[0][:-1]); s.pushR(top[0][-1]); s.pos -= 1; break
        return True
    def norm(s):
        def side(pieces, lblank, rblank):
            out = []
            def add(p):
                if isinstance(p, str):
                    if not p: return
                    if out and isinstance(out[-1], str): out[-1] += p
                    else: out.append(p)
                else:
                    w, c = p
                    if c.const(): add(w * c.c); return
                    if w == '10':
                        m = c.min()
                        if m is not None and m >= 1: add('1'); add(('01', c - 1)); add('0'); return
                    if out and not isinstance(out[-1], str) and out[-1][0] == w: out[-1] = (w, out[-1][1] + c)
                    else: out.append((w, c))
            if lblank: add('00')
            for p in pieces: add(p)
            if rblank: add('00')
            ch = True
            while ch:
                ch = False; new = []
                for p in out:
                    if isinstance(p, str):
                        while p.startswith('01') and new and not isinstance(new[-1], str) and new[-1][0] == '01':
                            new[-1] = ('01', new[-1][1] + 1); p = p[2:]; ch = True
                        if p:
                            if new and isinstance(new[-1], str): new[-1] += p
                            else: new.append(p)
                    else:
                        if p[0] == '01':
                            while new and isinstance(new[-1], str) and new[-1].endswith('01'):
                                new[-1] = new[-1][:-2]; p = ('01', p[1] + 1); ch = True
                                if not new[-1]: new.pop()
                            if new and not isinstance(new[-1], str) and new[-1][0] == '01': p = ('01', new.pop()[1] + p[1]); ch = True
                        new.append(p)
                out = new
            if lblank and out and isinstance(out[0], str):
                out[0] = out[0].lstrip('0')
                if not out[0]: out.pop(0)
            if rblank and out and isinstance(out[-1], str):
                out[-1] = out[-1].rstrip('0')
                if not out[-1]: out.pop()
            return tuple(out)
        return (s.lend, side(s.L, s.lend == 'blank', False), s.q, side(list(reversed(s.R)), False, s.rend == 'blank'), s.rend)
    def __repr__(s):
        f = lambda p: p if isinstance(p, str) else '(%s)^[%r]' % p
        n = s.norm()
        return '%s %s <%s> %s %s' % (n[0], ' '.join(map(f, n[1])), 'ABCDEF'[s.q], ' '.join(map(f, n[3])), n[4])

def reach(start, goal, maxsteps=20000, trace=False):
    g = goal.norm() if goal is not None else None
    for n in range(maxsteps):
        if trace: print(n, start)
        if n and g is not None and start.norm() == g: return n
        if not start.step():
            if goal is None: return n
            raise Fail('halts before the goal: ' + repr(start))
    raise Fail('goal not reached: ' + repr(start))
