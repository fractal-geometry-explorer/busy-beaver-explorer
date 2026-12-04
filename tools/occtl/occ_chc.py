"""Relational stage of the one-counter CTL search.

Same abstraction as occ.c (window of k cells per side, rest = (automaton state, counter)), with exact unbounded
counters.  One Horn predicate per control tuple (s, h, lw, lq, rw, rq) over the two counters (lc, rc).  Spacer either
finds an inductive invariant that excludes every halting control (a candidate proof: linear constraints, possibly
with mod, on lc and rc per control), or a path to a halt (the abstraction is too coarse), or times out.

usage: python3 occ_chc.py MACHINE k ruleL ruleR SECONDS
"""
import sys, time
from z3 import *

RULES = [
    (1, [[0, 0]], [[0, 1]], 'ones'),
    (2, [[0, 1], [1, 1]], [[0, 1], [1, 1]], 'len'),
    (2, [[0, 1], [1, 1]], [[0, 0], [1, 0]], 'zin'),
    (3, [[0, 1], [2, 1], [2, 1]], [[0, 1], [0, 0], [0, 1]], 'blocks'),
    (3, [[0, 1], [2, 1], [2, 1]], [[0, 1], [0, 1], [0, 1]], 'ones2'),
    (3, [[0, 1], [2, 1], [2, 1]], [[0, 1], [1, 1], [1, 1]], 'len2'),
    (3, [[0, 1], [2, 1], [2, 1]], [[0, 0], [1, 0], [1, 0]], 'zin2'),
    (1, [[0, 0]], [[0, 0]], 'none'),
    (3, [[0, 1], [2, 1], [2, 1]], [[0, 0], [1, 0], [0, 0]], 'ends'),
]


def parse(m):
    T = {}
    for s, g in enumerate(m.split('_')):
        for x in range(2):
            t = g[3 * x:3 * x + 3]
            T[s, x] = None if t[0] == '-' else (int(t[0]), t[1] == 'R', ord(t[2]) - 65)
    return T


def valid_sets(rule, B=40):
    """For each automaton state, the counter values it can have: ('eq0') or ('ge', m)."""
    n, d, a, _ = rule
    val = {(0, 0)}
    ch = True
    while ch:
        ch = False
        for (q, c) in list(val):
            for x in range(2):
                v = (d[q][x], c + a[q][x])
                if v[1] <= B and v not in val:
                    val.add(v); ch = True
    out = {}
    for q in range(n):
        cs = sorted(c for (qq, c) in val if qq == q)
        if not cs: out[q] = None; continue
        if cs == [0] and all(not (d[p][x] == q and a[p][x] > 0) for p in range(n) for x in range(2)) and q == 0 and \
                all(d[p][x] != 0 or p == 0 for p in range(n) for x in range(2)):
            out[q] = ('eq0',)
        else:
            m = cs[0]
            assert cs == list(range(m, B + 1)), (rule[3], q, cs[:10])
            out[q] = ('ge', m)
    return out


def build(m, k, rl, rr):
    T = parse(m)
    RL, RR = RULES[rl], RULES[rr]
    VL, VR = valid_sets(RL), valid_sets(RR)
    km = (1 << k) - 1

    def pres(rule, V, q):
        n, d, a, _ = rule
        return [(x, qp, a[qp][x]) for qp in range(n) for x in range(2) if d[qp][x] == q and V[qp] is not None]

    def vcon(V, q, c):
        v = V[q]
        return c == 0 if v[0] == 'eq0' else c >= v[1]

    start = (0, 0, 0, 0, 0, 0)
    ctl = {start: 0}; order = [start]; edges = []  # (i, j, kind, data)
    i = 0
    while i < len(order):
        C = order[i]; s, h, lw, lq, rw, rq = C
        t = T[s, h]
        if t is not None:
            w, right, ns = t
            if right:
                out = (lw >> (k - 1)) & 1 if k else w
                nlw = ((lw << 1) | w) & km if k else 0
                nlq = RL[1][lq][out]; al = RL[2][lq][out]
                for (x, qp, ar) in pres(RR, VR, rq):
                    if k: nh = rw & 1; nrw = (rw >> 1) | (x << (k - 1))
                    else: nh = x; nrw = 0
                    D = (ns, nh, nlw, nlq, nrw, qp)
                    if D not in ctl: ctl[D] = len(order); order.append(D)
                    edges.append((i, ctl[D], ('R', al, ar, qp)))
            else:
                out = (rw >> (k - 1)) & 1 if k else w
                nrw = ((rw << 1) | w) & km if k else 0
                nrq = RR[1][rq][out]; ar = RR[2][rq][out]
                for (x, qp, al) in pres(RL, VL, lq):
                    if k: nh = lw & 1; nlw = (lw >> 1) | (x << (k - 1))
                    else: nh = x; nlw = 0
                    D = (ns, nh, nlw, qp, nrw, nrq)
                    if D not in ctl: ctl[D] = len(order); order.append(D)
                    edges.append((i, ctl[D], ('L', al, ar, qp)))
        i += 1
    return T, order, edges, VL, VR


def solve(m, k, rl, rr, tmo, verbose=True):
    T, order, edges, VL, VR = build(m, k, rl, rr)
    fp = Fixedpoint(); fp.set(engine='spacer'); fp.set('timeout', tmo * 1000)
    P = [Function('P%d' % i, IntSort(), IntSort(), BoolSort()) for i in range(len(order))]
    for p in P: fp.register_relation(p)
    Bad = Function('Bad', BoolSort()); fp.register_relation(Bad)
    lc, rc, lc2, rc2 = Ints('lc rc lc2 rc2')
    for v in (lc, rc, lc2, rc2): fp.declare_var(v)
    fp.rule(P[0](0, 0))
    for (i, j, (kind, al, ar, qp)) in edges:
        if kind == 'R':  # left pushed (lc+al), right popped: rc = rc2 + ar
            v = VR[qp]
            g = [rc2 == rc - ar, rc2 >= 0, lc2 == lc + al, (rc2 == 0) if v[0] == 'eq0' else (rc2 >= v[1])]
        else:
            v = VL[qp]
            g = [lc2 == lc - al, lc2 >= 0, rc2 == rc + ar, (lc2 == 0) if v[0] == 'eq0' else (lc2 >= v[1])]
        fp.rule(P[j](lc2, rc2), [P[i](lc, rc)] + g)
    nb = 0
    for i, C in enumerate(order):
        if T[C[0], C[1]] is None:
            fp.rule(Bad(), [P[i](lc, rc)]); nb += 1
    if nb == 0:
        return 'NOBAD', len(order), None
    t0 = time.time()
    try:
        r = fp.query(Bad())
    except Z3Exception as e:
        return 'EXC ' + str(e)[:80], len(order), None
    dt = time.time() - t0
    if r == unsat:
        return 'PROVED %.1fs' % dt, len(order), fp
    if r == sat:
        return 'HALT %.1fs' % dt, len(order), None
    return 'UNKNOWN %.1fs' % dt, len(order), None


if __name__ == '__main__':
    m, k, rl, rr, tmo = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    res, nc, fp = solve(m, k, rl, rr, tmo)
    print(m, k, RULES[rl][3], RULES[rr][3], 'controls=%d' % nc, res, flush=True)
    if fp is not None and len(sys.argv) > 6:
        print(fp.get_answer())
