"""Symbolic run of a change of stage over left units with zero runs of any length (1LE table).
Cells are 0/1 or Rep blocks: count v + c (v >= 0 a free variable or none), pattern in tape order away from the head.
Macro steps: walkL (StageChange.lean: A on 1, left rep 001 -> right rep 101, 7 steps a copy) and walkR (B, right
rep 110 -> left rep 100, 5 steps a copy).  Otherwise a block is peeled one copy (branching v = 0 / v >= 1 when
c = 0).  The left tape past the explicit units is `rest`: entering its boundary cell in D is an increment (linc,
the head returns in E); a move left onto it in another state branches on the next unit (Z = a run of zero digits
of any length >= 1, 1, 2, s, top).  Stops at an event: A on 0, 11 to the right (not 0011 after), 0 on the left,
pos != 0.  Run from the 0LB folder's py/ (imports stage_trans_gen for the table).
usage: python3 symwalk.py [maxunits] [cls prefix...]"""
import sys, itertools
from collections import Counter
sys.path.insert(0, '.')
import stage_trans_gen as g
TR = g.TR
LW = {0: (0, 1), 1: (1, 1), 2: (1, 0), 's': (1, 0, 1)}
NV = itertools.count()


class Rep:
    def __init__(s, v, c, pat):
        s.v, s.c, s.pat = v, c, tuple(pat)
    def __eq__(s, o):
        return isinstance(o, Rep) and (s.v, s.c, s.pat) == (o.v, o.c, o.pat)
    def __repr__(s):
        return '[%s%s]^%s' % (''.join(map(str, s.pat)), '', ('%s+%d' % (s.v, s.c)) if s.v else s.c)


def unit_cells(u):
    """cells of a unit nearest first, its 0 cell last; Z: a zero run"""
    if u == 'Z':
        return [Rep('k%d' % next(NV), 1, (0, 1, 0))]
    if u == 'top':
        return [1, 'BLANK']
    return list(LW[u]) + [0]


def rotr(p):
    return (p[-1],) + p[:-1]


def absorb(T):
    """concrete cells equal to a following block's pattern join it"""
    changed = True
    while changed:
        changed = False
        for i, x in enumerate(T):
            if isinstance(x, Rep):
                n = len(x.pat)
                if i - n >= 1 and all(not isinstance(y, Rep) for y in T[i - n:i]) and tuple(T[i - n:i]) == x.pat:
                    T[i - n:i + 1] = [Rep(x.v, x.c + 1, x.pat)]
                    changed = True
                    break
    return [x for x in T if not (isinstance(x, Rep) and x.v is None and x.c == 0)]


class St:
    def __init__(s, L, R, q, pos, units, log):
        s.L, s.R, s.q, s.pos, s.units, s.log = L, R, q, pos, units, log
    def copy(s):
        return St(list(s.L), list(s.R), s.q, dict(s.pos), list(s.units), list(s.log))
    def sub(s, v, val):
        f = lambda x: x if not (isinstance(x, Rep) and x.v == v) else (
            Rep(None, x.c, x.pat) if val == 0 else Rep(v, x.c + 1, x.pat))
        s.L, s.R = [f(x) for x in s.L], [f(x) for x in s.R]
        if v in s.pos:
            if val == 'succ': s.pos[''] = s.pos.get('', 0) + s.pos[v]
            else: del s.pos[v]
        s.log.append('%s:=%s' % (v, val))
    def mv(s, d, v=None):
        s.pos[v or ''] = s.pos.get(v or '', 0) + d
    def posstr(s):
        return ' + '.join('%d%s' % (c, v) for v, c in sorted(s.pos.items()) if c) or '0'


def peel_front(T, st, stack):
    """make T[0] concrete; returns False if the state was split (caller continues with st)"""
    x = T[0]
    if x.c == 0:
        a = st.copy(); a.sub(x.v, 0); stack.append(a)
        st.sub(x.v, 'succ')
        return False
    T[0:1] = list(x.pat) + [Rep(x.v, x.c - 1, x.pat)]
    return True


def run(st0, maxu, maxit=6000):
    stack, res = [st0], []
    while stack:
        st = stack.pop()
        it = 0
        while True:
            it += 1
            if it > maxit:
                res.append(('loop', st)); break
            st.L, st.R = absorb(st.L), absorb(st.R)
            if (it > 1 and st.q == 'A' and st.R[:3] == [0, 1, 1] and st.L[:1] == [0]
                    and st.R[3:7] != [0, 0, 1, 1] and any(st.pos.values())):
                res.append(('event', st)); break
            if not st.R:
                res.append(('right', st)); break
            if isinstance(st.R[0], Rep):
                x = st.R[0]
                if st.q == 'B' and x.pat == (1, 1, 0):
                    st.R.pop(0); st.L.insert(0, Rep(x.v, x.c, (1, 0, 0)))
                    st.mv(3 * x.c); st.mv(3, x.v) if x.v else None
                    st.log.append('walkR'); continue
                peel_front(st.R, st, stack); continue
            x = st.R[0]
            # walk-enabling rotations
            if (st.q == 'B' and len(st.R) > 1 and isinstance(st.R[1], Rep) and st.R[1].pat[-1] == x
                    and rotr(st.R[1].pat) == (1, 1, 0)):
                y = st.R[1]; st.R[0:2] = [Rep(y.v, y.c, (1, 1, 0)), x]; continue
            if st.q == 'A' and x == 1 and len(st.L) > 1 and not isinstance(st.L[0], Rep) and isinstance(st.L[1], Rep) \
                    and st.L[1].pat[-1] == st.L[0] and rotr(st.L[1].pat) == (0, 0, 1):
                y = st.L[1]; st.L[0:2] = [Rep(y.v, y.c, (0, 0, 1)), st.L[0]]
            if st.q == 'A' and x == 1 and st.L and isinstance(st.L[0], Rep) and st.L[0].pat == (0, 0, 1):
                y = st.L.pop(0)
                st.R.insert(1, Rep(y.v, y.c, (1, 0, 1)))
                st.mv(-3 * y.c); st.mv(-3, y.v) if y.v else None
                st.log.append('walkL'); continue
            if x == 'BLANK':
                x = 0; st.R[0] = 0; st.R.insert(1, 'BLANK') if False else None
            w, d, q2 = TR[(st.q, x)]
            if d == 'L':
                if not st.L:
                    if len(st.units) >= maxu:
                        res.append(('left', st)); break
                    for u in ('Z', 1, 2, 's', 'top'):
                        b = st.copy(); b.units.append(u); b.L = unit_cells(u); b.log.append('x%s%s' % (st.q, ''.join(str(c) for c in st.R[:3] if not isinstance(c, Rep))))
                        stack.append(b)
                    break
                if st.L[0] == 'BLANK':
                    st.L.insert(1, 'BLANK'); st.L[0] = 0
                if isinstance(st.L[0], Rep):
                    peel_front(st.L, st, stack); continue
                st.R[0] = w; st.R.insert(0, st.L.pop(0)); st.mv(-1)
            else:
                st.R[0] = w; st.L.insert(0, st.R.pop(0)); st.mv(1)
            st.q = q2
            if not st.L and st.q == 'D':
                # increment of rest: the head returns one cell right in E
                st.log.append('linc'); st.L.insert(0, st.R.pop(0)); st.q = 'E'; st.mv(1)
                st.units.append('+')
    return res


def start(cls, prefix):
    L = [0]
    for u in prefix:
        L += unit_cells(u)
    if cls[0] == 'D':
        R, q = [1 if cls == 'D2' else 0] + g.DR + [0, 0, 0, 1] * 6, 'D'
    else:
        R, q = [1] + g.AR + [0, 0, 0, 1] * 6, 'A'
    return St(L, R, q, {}, list(prefix), [])


if __name__ == '__main__':
    maxu = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    tot = Counter()
    for cls in ('D2', 'D3', 'A'):
        for P in [('s',), (0, 's'), (1, 's'), (2, 's')]:
            for r in run(start(cls, P), maxu):
                kind, st = r
                tot[(cls, kind)] += 1
                print(cls, ''.join(map(str, P)), kind, 'units', ' '.join(map(str, st.units[len(P):])),
                      'pos', st.posstr(), ' '.join(st.log[-6:]) if kind != 'event' else ' '.join(l for l in st.log if l in ('walkL', 'walkR', 'linc')))
    print(tot)
