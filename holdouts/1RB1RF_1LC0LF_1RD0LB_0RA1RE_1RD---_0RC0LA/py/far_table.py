#!/usr/bin/env python3
"""The lower bound of lean/Lower.lean and lean/FarCert.lean for the carries that a group list can still take (27 December 2026).

A group g of size c maps the bound x of the groups beyond it to 2^c x + LB[g].  The far end is taken from a table: its lines are
the far ends of size about 3 that the rounds below reach, each with the largest numbers that satisfy all local conditions.

    python3 far_table.py lp        # the constants LB again by linear programming (needs scipy), compared with Lower.lean
    python3 far_table.py check     # the table again, compared with FarCert.lean, and its local conditions
    python3 far_table.py rounds    # the bound along 13 rounds of both real starts, in units of 2^size (about a minute)
    python3 far_table.py lean      # the table as a Lean term
"""
import os, re, sys, textwrap
from epoch_jump import MRs, Old, Rs, after_overflow, core, epoch, isPass, push, used_up, word
from race_cert import CL, START
from read_graph import cut
from tape_code import groups

LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean')
ROWS = 64


def cp(p, q):
    """The size of a group."""
    if p < 2:
        return 0
    e = p + 1 if q == 1 else p + q - 4
    return e // 3 + (1 if e % 3 == 2 and q != 1 else 0)


GROUPS = [(p, q) for p in range(2, 10) for q in range(1, 13) if CL(p, q)]
PASS = [g for g in GROUPS if isPass(*g)]


def constants():
    s = open(os.path.join(LEAN, 'Lower.lean')).read()
    rows = re.findall(r'\[([-0-9, ]+)\]', s[s.index('def loT'):s.index('def lb')])
    return {(p + 2, q + 1): int(x) for p, r in enumerate(rows) for q, x in enumerate(r.split(','))}


LB = constants()


def flat(gs):
    """Runs (p, q, n), nearest first, as single groups."""
    return tuple(g[:2] for g in gs for _ in range(g[2]))


def runs(gs):
    out = []
    for g in gs:
        push(out, g + (1,))
    return out


def lin(gs):
    """The map x -> 2^s x + c of single groups, nearest first."""
    s = c = 0
    for g in gs:
        c += LB[g] << s; s += cp(*g)
    return s, c


def size(gs): return sum(cp(*g) for g in gs)


class Table:
    """The largest bound for far ends that has all local conditions; a list of size over s0 is cut behind its first s0."""

    def __init__(self, s0=3):
        self.s0, self.m = s0, {}

    def cutoff(self, L):
        S = 0
        for i in range(len(L) - 1, -1, -1):
            if S >= self.s0:
                return L[:i + 1], L[i + 1:]
            S += cp(*L[i])
        return (), L

    def v(self, L):
        if L not in self.m:
            a, far = self.cutoff(L)
            if a:
                s, c = lin(a); r = (self.v(far) << s) + c
            elif L[0][1] == 1 and L[0][0] > 1:
                # a carry turns here together with a group g in front; g must stay in the closed set
                r = min((self.v(n + L[1:]) + 1 - LB[g]) >> cp(*g) for g in PASS for n in [flat(MRs(*g, L[0][0] + 1))]
                        if all(CL(*h) for h in n))
            else:
                o = core(runs(L)); r = 0 if o is None else 1 + self.v(flat(o))
            self.m[L] = r
        return self.m[L]

    def lines(self):
        E = {L: v for L, v in self.m.items() if not self.cutoff(L)[0]}
        for q in (2, 3, 4):
            E.setdefault(((1, q),), 4 - q)
        return E


def far_part(g, most=14):
    """The groups at the far end up to size `most`; long runs of groups of size 0 are cut, since they do not count."""
    L = ()
    for p, q, n in reversed(g):
        L = ((p, q),) * min(n, 6) + L
        if size(L) > most:
            break
    return L[1:] if L[0][1] == 1 and L[0][0] > 1 else L


def follow(gs, tab):
    """One round: the next word, and the least bound / 2^size from pass 4 on and the bound when the old tape is used up."""
    gs, y = after_overflow(gs, Old([], [])); xs = []; done = [None]

    def tr(k, g, u):
        if done[0] is None and g and g[-1][0] == 1:
            if used_up(u):
                done[0] = k; return
            L = far_part(g); x = tab.v(L) / 2 ** size(L)
            if k > 3 or not xs:
                xs.append(x)
    _, gs, _ = epoch(gs, y, tr)
    return gs, min(xs), xs[-1], done[0]


def ends(k): return ''.join('w' * 2 ** i + 'f' for i in range(2, k + 1)) + 'WW'


def build(show=False):
    tab = Table()
    for k in (3, 4, 5):
        for h in ('awfwwf', 'gff'):
            follow(groups(h + ends(k)), tab)
    for S in 'AE':
        w = word(START[S][1])
        for e in range(1, 14):
            w, a, b, k = follow(w, tab); w = cut(w, 60)
            if show:
                print('start %s, round %2d: least %.3f, last %.3f times 2^size; old tape used up at pass %d' % (S, e, a, b, k), flush=True)
    return tab


def best(D, L):
    """The best bound the lines D give for the list L."""
    xs = [(D[L[i:]] << s) + c for i in range(len(L)) if L[i:] in D for s, c in [lin(L[:i])]]
    return max(xs) if xs else -10 ** 9


def conditions(D):
    bad = 0
    for L, v in D.items():
        if L[0][1] == 1 and L[0][0] > 1:
            bad += best(D, L[1:]) < v // 2 - 2
            for g in PASS:
                n = flat(MRs(*g, L[0][0] + 1)); bad += best(D, n + L[1:]) < (v << cp(*g)) + LB[g] - 1
        else:
            o = core(runs(L)); bad += v > 0 if o is None else best(D, flat(o)) < v - 1
    return bad


def key(L):
    k = 0
    for p, q in L:
        k = (k * 5 + 13 * p + q) % ROWS
    return k


def lean(D):
    B = [[] for _ in range(ROWS)]
    for L, v in sorted(D.items()):
        B[key(L)].append('([%s], %d)' % (', '.join('(%d, %d)' % g for g in L), v))
    rows = ['[%s]' % ', '.join(b) for b in B]
    return '\n'.join('\n'.join(textwrap.wrap('  ' + ('[' if i == 0 else ' ') + r + (',' if i < ROWS - 1 else ']'), 150,
                                               subsequent_indent='     ')) for i, r in enumerate(rows))


def check():
    D = build().lines(); s = open(os.path.join(LEAN, 'FarCert.lean')).read()
    same = lean(D) in s; bad = conditions(D)
    print('%d far ends, at most %d groups, bounds %d to %d; same as FarCert.lean: %s; conditions that fail: %d'
          % (len(D), max(map(len, D)), min(D.values()), max(D.values()), same, bad))
    return same and not bad


def lp():
    """Largest constants with: a pass lowers the bound by at most one, for any groups of the set and any bound >= 0 (or >= 1) beyond."""
    import numpy as np
    from scipy.optimize import linprog
    ix = {g: i for i, g in enumerate(GROUPS)}; A = []; b = []

    def add(old, new, x0, sub):
        # 2^t (x - sub) + new constants >= 2^s x + old constants - 1 for x >= x0
        row = np.zeros(len(GROUPS)); s = t = 0
        for g in old:
            row[ix[g]] += 2.0 ** s; s += cp(*g)
        for g in new:
            row[ix[g]] -= 2.0 ** t; t += cp(*g)
        assert t >= s
        A.append(row); b.append(2.0 ** t * (x0 - sub) - 2.0 ** s * x0 + 1)
    for g in GROUPS:
        if isPass(*g):
            add([g], flat(Rs(*g)), 1, 1)
            for p in range(2, 8):
                add([g, (p, 1)], flat(MRs(*g, p + 1)), 0, 0)
        elif g[1] >= 4:
            add([g], ((2, 1),) * ((g[1] - 4) // 3) + ((g[0] + 1, 3),), 0, 0)
    r = linprog([-0.5 ** cp(*g) for g in GROUPS], A_ub=np.array(A), b_ub=b, method='highs',
                bounds=[(-10 ** 6, 0 if isPass(*g) else 2 ** cp(*g)) for g in GROUPS])
    diff = [g for g, x in zip(GROUPS, r.x) if abs(x - LB[g]) > 1e-6]
    print('linear program: status %d; groups whose constant differs from Lower.lean: %s' % (r.status, diff or 'none'))
    return r.status == 0 and not diff


if __name__ == '__main__':
    a = sys.argv[1:] or ['check']
    if a[0] == 'lean':
        print(lean(build().lines())); good = True
    else:
        good = {'lp': lp, 'check': check, 'rounds': lambda: bool(build(True))}[a[0]]()
        print('OK' if good else 'FAILED')
    sys.exit(not good)
