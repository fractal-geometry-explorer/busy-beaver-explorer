#!/usr/bin/env python3
"""The collapses ahead of the top digits of the nested ternary counter (c1..c4), by arithmetic (14 December 2026).

The counter of `py/oacc.py`, read at the start of a top-level period (the far end's wall pattern recurs): plain digit j
(j = 0 is the top digit, next to the far gadget) loses exactly drain(j) = 6 * 3^j blocks per period.  Unlike
b1/b2 (holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/margins.py, whose model this is) the top digit obeys
the same law.  So digit j has a lifetime a_j / drain(j) in periods, and the future of today's top digits is decided
by comparing these numbers:

  * the digit with the smallest lifetime runs out first;
  * j = 0, a far-end collapse: the top digit goes, every newer digit moves one place up (its lifetime triples);
  * j > 0, a middle collapse: its margin (the run beside it) is a_(j-1) at that moment; a_(j-1) and a_(j+1) merge into
    one digit at place j-1 and every newer digit moves two places up (lifetime x 9);
  * the deepest tracked digit running out is 'open' (its newer neighbour is not tracked): the itinerary stops there.

The merge and far-end constants (a few blocks, measured below) are left out; they matter only for margins of a few
blocks.  Digits born later never change the drains of older digits.

    python3 py/cmargins.py snap c3|c4 STATE.txt OUT.txt     run oacc to two consecutive period starts; write the
                                                           step count and the top 200 plain runs of each
    python3 py/cmargins.py itinerary FILE [M]               every collapse of the top M (default 200) digits
    python3 py/cmargins.py check OLD NEW                    the model run from OLD against NEW (a later run state)

Data (data/cmargins_*.txt, from the long runs' checkpoints): c3 at 10^640 and 10^2001, c4 at 10^641 and 10^1901.
"""
import math
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
TOPN = 200


def drain(j):
    return 6 * 3 ** j


def plain(dig):
    """runs of the plain digits from the top: skip the far gadget (non-ZOT walls and [0] entries)"""
    i = 0
    while i < len(dig) and (dig[i][0] not in 'ZOT' or dig[i][1] == 0):
        i += 1
    out = []
    while i < len(dig) and dig[i][0] in 'ZOT':
        out.append(dig[i][1])
        i += 1
    return out


def snap(which, path, out):
    os.environ.setdefault('OJTHR', '3')
    sys.path.insert(0, HERE)
    import oacc as O
    import caccel as C
    C.use(which)
    n, T, st = O.load(path)
    e = O.Engine(st, T, n)

    def sig(s):
        return tuple(w for w, r in s[1][:3]) + tuple(r for w, r in s[1][:3] if r < 3)
    p0 = sig(e.st)
    while sig(e.st) == p0:
        e.step()
    S0 = sig(e.st)
    snaps = [(e.T, e.st)]
    while len(snaps) < 2:
        p = sig(e.st)
        e.step()
        if sig(e.st) == S0 and p != S0:
            snaps.append((e.T, e.st))
    with open(out, 'w') as f:
        f.write('# %s: step count, then the top %d plain runs, at two consecutive period starts (far end %s)\n' % (
            which, TOPN, ' '.join(map(str, S0))))
        for T_, st_ in snaps:
            f.write('%d %s\n' % (T_, ' '.join(map(str, plain(st_[1])[:TOPN]))))


def load(path):
    L = [list(map(int, l.split())) for l in open(path) if l.strip() and not l.startswith('#')]
    (_, *pa), (T1, *a) = L[-2], L[-1]
    k = 0
    while k < min(len(a), len(pa)) and pa[k] - a[k] == drain(k):
        k += 1
    return T1, a, k


def run(a, tmax=None):
    a = [F(x) for x in a]
    gid = list(range(len(a)))
    t, ev = F(0), []
    while a:
        life = [a[j] / drain(j) for j in range(len(a))]
        k = min(range(len(a)), key=lambda j: life[j])
        dt = life[k]
        if tmax is not None and t + dt > tmax:
            dt = tmax - t
            return tmax, [a[j] - drain(j) * dt for j in range(len(a))], gid, ev
        a = [a[j] - drain(j) * dt for j in range(len(a))]
        t += dt
        if k == 0:
            ev.append(dict(t=t, kind='far', k=0, g=gid[0], margin=a[1] if len(a) > 1 else None))
            del a[0], gid[0]
            continue
        if k == len(a) - 1:
            ev.append(dict(t=t, kind='open', k=k, g=gid[k], margin=a[k - 1]))
            return t, a, gid, ev
        ev.append(dict(t=t, kind='mid', k=k, g=gid[k], margin=a[k - 1]))
        a[k - 1] = a[k - 1] + a[k + 1]
        del a[k:k + 2], gid[k:k + 2]
    return t, a, gid, ev


def fmt(x):
    if x is None:
        return '-'
    x = F(x)
    if abs(x) < 10 ** 9:
        return str(int(x)) if x.denominator == 1 else '%.1f' % float(x)
    n = int(x)
    return '%s.%se%d' % (str(n)[0], str(n)[1:4], len(str(n)) - 1)


def lg(T):
    s = str(T)
    return len(s) - 1 + math.log10(int(s[:15]) / 10 ** (min(15, len(s)) - 1))


def itinerary(path, m=TOPN, show=30):
    T0, a, k = load(path)
    k = min(k, m)
    print('start at 10^%.3f steps; the top %d plain digits obey the drain law 6*3^j per period; tracking %d' % (
        lg(T0), min(len(a), TOPN), k))
    _, _, _, ev = run(a[:k])
    mids = [e for e in ev if e['kind'] == 'mid']
    print('%d collapses before the itinerary leaves the tracked digits: %d at the far end, %d in the middle' % (
        len(ev), sum(e['kind'] == 'far' for e in ev), len(mids)))
    print('%4s %14s %6s %6s %6s %14s' % ('#', 't (periods)', 'kind', 'place', 'digit', 'margin'))
    for i, e in enumerate(ev[:show]):
        print('%4d %14s %6s %6d %6d %14s' % (i + 1, fmt(e['t']), e['kind'], e['k'], e['g'], fmt(e['margin'])))
    if len(ev) > show:
        print('   ... %d more' % (len(ev) - show))
    ms = sorted(e['margin'] for e in mids + [e for e in ev if e['kind'] == 'open'])
    if ms:
        print('smallest margins of middle collapses: %s' % ', '.join(fmt(x) for x in ms[:6]))
    fars = [e['margin'] for e in ev if e['kind'] == 'far' and e['margin'] is not None]
    if fars:
        print('far-end collapses: the new top digit has at least %s blocks' % fmt(min(fars)))


def check(old, new, m=120):
    """Run the model from OLD (top m digits) and find the period count t at which it equals NEW up to a phase."""
    T0, a, k = load(old)
    T1, b, kb = load(new)
    a = a[:min(k, m)]
    _, _, _, evall = run(a)
    best = None
    for t0 in [F(0)] + [e['t'] for e in evall]:     # the top digit falls by 6 per period between collapses
        _, am, _, _ = run(a, tmax=t0)
        if len(am) < 8:
            break
        tc = int(t0 + (am[0] - b[0]) / drain(0))
        for t in (tc - 1, tc, tc + 1, tc + 2):
            if t < t0:
                continue
            _, am, gid, ev = run(a, tmax=F(t))
            sh = (b[1] - am[1]) / drain(1)
            if -1 < sh < 1 and abs(b[0] - am[0] - sh * drain(0)) <= 6:
                best = (t, sh, am, ev)
                break
        if best:
            break
    t, sh, am, ev = best
    res = [b[i] - am[i] - sh * drain(i) for i in range(min(len(am), len(b)))]
    n = 1
    while n < len(res) and res[n] == 0:
        n += 1
    print('model from 10^%.3f, %d periods (plus a phase of %s period): digits 1..%d of the state at 10^%.3f exactly; '
          'top digit: model %s, run %d' % (lg(T0), t, fmt(sh), n - 1, lg(T1), fmt(am[0] + sh * drain(0)), b[0]))
    for e in ev:
        print('  collapse on the way: %s, place %d, after %s periods, margin %s' % (e['kind'], e['k'], fmt(e['t']), fmt(e['margin'])))
    if n < len(res):
        print('  below place %d the run differs by %s (place %d), %s (place %d): a constant number of blocks taken by the '
              'merge, then the same shift scaled by 3 per place' % (n - 1, fmt(res[n]), n, fmt(res[n + 1]), n + 1))
        ok = all(res[i] == res[n] * 3 ** (i - n) for i in range(n, len(res)))
        print('  ... and the scaled shift holds for every tracked digit below: %s' % ok)


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'snap':
        snap(sys.argv[2], sys.argv[3], sys.argv[4])
    elif cmd == 'itinerary':
        itinerary(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else TOPN)
    elif cmd == 'check':
        check(sys.argv[2], sys.argv[3])
