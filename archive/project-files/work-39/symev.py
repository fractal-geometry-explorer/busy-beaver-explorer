"""Symbolic event map: from a symbolic event (or frame), cycles with phase jumps, to the next event."""
import sys
sys.path.insert(0, '.')
import symsim
from symsim import Lin, Split, parse_sym, ASSUME
from sweeps import Sim, show, norm

M_END = 4      # a jumped count is left at M_END + residue


def subst_all(x, v, P, r):
    if isinstance(x, Lin):
        return x.subst(v, P, r, v)
    if isinstance(x, list):
        return [subst_all(y, v, P, r) for y in x]
    if isinstance(x, tuple):
        return tuple(subst_all(y, v, P, r) for y in x)
    return x


def cyc(st, qu, cons, maxmoves=200000):
    """One cycle from a frame; returns ('split', v, P) or (kind, stack, queue)."""
    symsim.CONS[:] = cons
    s = Sim()
    s.side = {'L': [list(x) for x in st], 'R': [list(x) for x in qu]}
    s.d, s.q, s.w = 'R', 'E', (1, 0)
    try:
        for _ in range(maxmoves):
            r = s.move()
            if r == 'halt':
                return ('HALT',)
            if r == 'turn' and s.d == 'L':
                R = s.side['R']
                if not (len(R) == 1 and R[0][0] == (0,) and R[0][1] == 1):
                    return ('BOUNCE', norm(s.side['L']), norm(R))
            if r == 'turn' and s.d == 'R':
                L = norm(s.side['L'])
                ev = len(L) == 1 and L[0][0] == (0,) and L[0][1] == 1
                return ('EVENT' if ev else 'FRAME', L, norm(s.side['R']))
        return ('MAX',)
    except Split as e:
        return ('split', e.var, e.P)


def shape(st, qu):
    return (tuple(w for w, c in st), tuple(w for w, c in qu))


def deltas(a, b):
    out = []
    for (w1, c1), (w2, c2) in zip(a, b):
        d = c2 - c1
        if isinstance(d, Lin):
            return None
        out.append(d)
    return out


def explore(st, qu, cons=(), case=(), depth=0, maxcyc=400, log=None):
    """Yields (case, cons, kind, stack, queue) at the next event (or bounce/halt/undecided)."""
    cons = list(cons)
    case = list(case)
    hist = []
    n = 0
    while n < maxcyc:
        n += 1
        r = cyc(st, qu, cons)
        if r[0] == 'split':
            v, P = r[1], r[2]
            if v is None:
                yield (case, cons, 'UNDECIDED', st, qu)
                return
            for rr in range(P):
                yield from explore(subst_all(st, v, P, rr), subst_all(qu, v, P, rr), subst_all(cons, v, P, rr),
                                   case + [(v, P, rr)], depth + 1, maxcyc - n, log)
            return
        if r[0] in ('HALT', 'BOUNCE', 'EVENT', 'MAX'):
            yield (case, cons, r[0], *(r[1:] if len(r) > 1 else ([], [])))
            return
        _, st2, qu2 = r
        if log is not None:
            log.append((show(st2)[:100], show(qu2)[:160]))
        hist.append((st, qu))
        # a phase: same shape twice with constant deltas
        if len(hist) >= 2 and shape(*hist[-1]) == shape(st2, qu2) == shape(*hist[-2]):
            dS1 = deltas(hist[-2][0], hist[-1][0]); dQ1 = deltas(hist[-2][1], hist[-1][1])
            dS = deltas(hist[-1][0], st2); dQ = deltas(hist[-1][1], qu2)
            if dS is not None and dQ is not None and dS == dS1 and dQ == dQ1:
                dec = [(i, qu2[i][1], -dQ[i]) for i in range(len(dQ)) if dQ[i] < 0]
                dec += [(None, st2[i][1], -dS[i]) for i in range(len(dS)) if dS[i] < 0]
                if dec and dec[0][0] is not None and isinstance(dec[0][1], Lin):
                    i0, c, dd = dec[0]
                    bad = None
                    for v, a in c.c.items():
                        if a % dd:
                            bad = v
                            break
                    if bad is not None:
                        for rr in range(dd):
                            yield from explore(subst_all(st2, bad, dd, rr), subst_all(qu2, bad, dd, rr),
                                               subst_all(cons, bad, dd, rr), case + [(bad, dd, rr)], depth + 1,
                                               maxcyc - n, log)
                        return
                    r0 = c.k % dd
                    K = (c - r0 - M_END) // dd
                    st2 = [[w, cc + d * K] for (w, cc), d in zip(st2, dS)]
                    qu2 = [[w, cc + d * K] for (w, cc), d in zip(qu2, dQ)]
                    for i, cc, d in dec[1:]:
                        pass
                    for (w, cc) in qu2 + st2:
                        if isinstance(cc, Lin) and not all(a > 0 for a in cc.c.values()):
                            cons.append(cc - M_END)      # race: this count must outlast the phase
                    if log is not None:
                        log.append(('JUMP', show(st2)[:100], show(qu2)[:160]))
                    hist = []
        st, qu = st2, qu2
    yield (case, cons, 'MAXCYC', st, qu)


def fmt_case(case):
    return ', '.join(f'{v}={P}{v}+{r}' for v, P, r in case) or 'all'


if __name__ == '__main__':
    word = sys.argv[1]
    st = [[(0,), 1]]
    qu = parse_sym(word)
    verbose = len(sys.argv) > 2
    log = [] if verbose else None
    for case, cons, kind, a, b in explore(st, qu, log=log):
        print(f'[{fmt_case(case)}] {kind}:', show(b)[:300])
        if cons:
            print('     needs:', ', '.join(f'{c} > 0' for c in cons))
    if verbose:
        for x in log:
            print('   ', *x)
