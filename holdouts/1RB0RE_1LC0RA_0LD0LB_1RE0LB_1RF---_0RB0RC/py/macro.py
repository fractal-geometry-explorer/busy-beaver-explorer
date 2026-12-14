"""The macro map of the table of 1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC (observed, 14 December 2026).

Read off exact runs (c/segs.c) and synthetic tapes; checked against every batch of the run from blank tape to
3·10^16 steps (macro_check.py) and against the whole tape at 10^280 steps (rsim_compare.py).  Not proved.

Tokens: x.p means 1^(x+1) 0 (10)^p 0.  After every batch of proved sweeps (A at the right end on blank) the tape is

    frozen segments  F_1 ... F_n   (each a pair X.y a.b, never touched again)
    active segment   X.y           (X ones, y pairs 10)
    companion        a.b           (a small counter)
    tail             P:  0.c                     (one token)
                     Q:  h.C 0.0 0.(C/2 - 3)     (h in {0, 2}, C even)

and the run alternates P and Q states.  The companion is a counter of its own: a step either moves four of its
ones into two pairs (a, b) -> (a - 4, b + 2), or, when a < 4, refills it from its pairs and makes the active
segment tick (y + 2 and X - 4):  (2, b) -> (2b - 2, 3),  (0, b) -> (2b - 4, 2).  X + 2y is constant.

    P -> Q:   the companion steps; C = c + 1 or c + 2 (whichever is even), h by the parity of c
              (normal step: c odd gives h = 2; refill step: c even gives h = 2).
    Q -> P:   if the tail allows (h = 2, or h = 0 when a = 0): the companion steps and c = 5C/2 + 1 (normal) or
              5C/2 - 1 (refill).
    Q -> push otherwise: the active segment freezes in the shape the step would have given it, and a new active
              segment X' = 2C - 16 (normal), 2C - 18 (refill from a = 2) or 2C - 14 (refill from a = 0) starts with
              companion 0.3 at y = 8, in a Q state with C' about C/2 (C/2 - 3 or C/2 - 4, or C/2 - 2 or C/2 - 3 when
              a = 0) and h' set by C mod 4.

So the tail number is a Collatz-like walk: a continue multiplies it by 5/2 (then +1 or +2), a push halves it, and the
choice is the parity of a number that the map keeps mixing.  Small tail values do halt (small_halts.py).
"""


def refill(a, b):
    return (2 * b - 2, 3) if a == 2 else (2 * b - 4, 2)


def p_to_q(y, a, b, c):
    """P state (y; a, b; c) -> Q state (y', a', b', h, C)."""
    if a >= 4:
        h, C = (0, c + 2) if c % 2 == 0 else (2, c + 1)
        return y, a - 4, b + 2, h, C
    d = 0 if a == 2 else 2
    a2, b2 = refill(a, b)
    h, C = (2, c + d) if c % 2 == 0 else (0, c + d + 1)
    return y + 2, a2, b2, h, C


def q_step(y, a, b, h, C):
    """Q state -> ('cont', y', a', b', c) or ('push', y', a', b', X', h', C') (y', a', b': the frozen shape)."""
    cont = (h == 0) if a == 0 else (h == 2)
    if a >= 4:
        ny, na, nb, sgn, dX = y, a - 4, b + 2, +1, 16
    else:
        (na, nb), ny, sgn, dX = refill(a, b), y + 2, -1, (18 if a == 2 else 14)
    if cont:
        return ('cont', ny, na, nb, 5 * C // 2 + sgn)
    if a == 0:
        h2, C2 = (0, C // 2 - 2) if C % 4 == 0 else (2, C // 2 - 3)
    else:
        h2, C2 = (0, C // 2 - 3) if C % 4 == 2 else (2, C // 2 - 4)
    return ('push', ny, na, nb, 2 * C - dX, h2, C2)


class Macro:
    """The macro state; ENTRY is the state of the run from blank tape after its batch at step 204,008."""
    ENTRY = dict(F=[], X=397, y=8, a=0, b=3, kind='Q', h=0, C=100, c=None, prefix=())

    def __init__(self, **kw):
        s = dict(self.ENTRY)
        s.update(kw)
        self.F = list(s['F'])
        self.prefix = list(s['prefix'])     # raw tokens left of the frozen segments (the runs of the siblings)
        self.X, self.y, self.a, self.b = s['X'], s['y'], s['a'], s['b']
        self.kind, self.h, self.C, self.c = s['kind'], s['h'], s['C'], s['c']
        self.pushes = self.conts = 0

    def tokens(self):
        t = list(self.prefix)
        for fx, fy, fa, fb in self.F:
            t += ['%d.%d' % (fx, fy), '%d.%d' % (fa, fb)]
        t += ['%d.%d' % (self.X, self.y), '%d.%d' % (self.a, self.b)]
        if self.kind == 'P':
            t += ['0.%d' % self.c]
        else:
            t += ['%d.%d' % (self.h, self.C), '0.0', '0.%d' % (self.C // 2 - 3)]
        return t

    def step(self):
        if self.kind == 'P':
            y2, self.a, self.b, self.h, self.C = p_to_q(self.y, self.a, self.b, self.c)
            self.X -= 2 * (y2 - self.y)
            self.y, self.kind = y2, 'Q'
            return 'P->Q'
        r = q_step(self.y, self.a, self.b, self.h, self.C)
        if r[0] == 'cont':
            _, y2, self.a, self.b, self.c = r
            self.X -= 2 * (y2 - self.y)
            self.y, self.kind = y2, 'P'
            self.conts += 1
            return 'cont'
        _, ny, na, nb, X2, self.h, self.C = r
        self.F.append((self.X - 2 * (ny - self.y), ny, na, nb))
        self.X, self.y, self.a, self.b, self.kind = X2, 8, 0, 3, 'Q'
        self.pushes += 1
        return 'push'


def parse(tokens):
    """A Macro whose tokens() are `tokens`, or None if the tail is not a P or Q tail of the map."""
    def tok(w):
        x, p = w.split('.')
        return int(x), int(p)
    try:
        if len(tokens) >= 5 and tokens[-2] == '0.0':
            (h, C), (_, k) = tok(tokens[-3]), tok(tokens[-1])
            if h not in (0, 2) or C % 2 or k != C // 2 - 3:
                return None
            (X, y), (a, b), rest, kw = tok(tokens[-5]), tok(tokens[-4]), tokens[:-5], dict(kind='Q', h=h, C=C)
        elif len(tokens) >= 3:
            (z, c) = tok(tokens[-1])
            if z != 0:
                return None
            (X, y), (a, b), rest, kw = tok(tokens[-3]), tok(tokens[-2]), tokens[:-3], dict(kind='P', c=c)
        else:
            return None
    except ValueError:
        return None
    return Macro(F=[], prefix=rest, X=X, y=y, a=a, b=b, **kw)
