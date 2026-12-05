#!/usr/bin/env python3
"""Every future collapse of today's digits, and its margin, by arithmetic alone (5 December 2026).

Read the tape at the start of each cycle (far end `[0]b2_3`).  Digit j (j = 0 is the oldest) then loses exactly
drain(j) blocks per cycle, drain(0) = 2 and drain(j) = 3^(j+1), except for the dozen digits of the low system at the
bottom (README, "The exact cycle law").  So each digit has a remaining lifetime l_j = a_j / drain(j) in cycles, and
the whole future of the digits that exist today is decided by comparing these numbers:

* time runs; the digit with the smallest l runs out first;
* the oldest digit running out is a **far-end collapse**: it goes, every newer digit moves one place towards the far
  end, so its drain is divided by 3 (its lifetime triples), and the new oldest drains 2 per cycle instead of 9;
* any other digit k running out is a **middle collapse**.  Its margin (the run beside it, which decides whether the
  collapse can halt: py/cascade.py) is the run of its older neighbour a_(k-1) at that moment.  Then **the two
  neighbours merge into one digit**, a_(k-1) + a_(k+1) + c with c a few blocks, at place k-1: every newer digit
  moves two places towards the far end and its lifetime grows 9-fold.

The merge is what the runs show: at the first middle collapse (2.06e35 steps) 473,513,913 and 2,841,083,638 blocks
became 3,314,597,534; at b1's collapse at 2.2e228 (margin 47) the oldest digit absorbed the third one and the fourth
moved from place 3 to place 1 (drain 81 -> 9).  (The pair rule of 4 December, "D_j + D_(j+1)", assumed the dead
digit simply drops out; the margins of first collapses are still D_j, later ones are not.)

Digits born after the start state are not in the list.  They do not change the drains of older digits, so the
itinerary below is exact for today's digits except at the boundary: a newborn that runs out merges its older
neighbour with the next newborn, which only makes that neighbour bigger (its own death later, its margins larger).

    python3 py/margins.py itinerary b1|b2 [--all]    all collapses of the digits of data/margins_start_<m>.txt
    python3 py/margins.py check b1|b2                the model against the logged runs
    python3 py/margins.py lifetimes b1|b2            lifetimes of the digits at the last checkpoint (2.6e261 / 2.0e261)

Inputs (state lines as lean.py logs them, `sweeps steps [run]wall ... [last] END`):
  data/margins_start_<m>.txt   the last two `[0]b2_3` lines of the long run's full state log (3.06e225 and 2.75e226
                               steps); the second is the start, the first fixes how many digits obey the drain law
  data/margins_ckpt_<m>.txt    the digits of the long run's last checkpoint (2.62e261 and 2.00e261 steps)
  data/<m>_lean_last.txt       the state at 6.1e135 (b1) and 5.0e137 (b2), for the check
"""
import math
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
LOG9 = math.log10(9)
C_MID, C_FAR = -4, -6     # blocks a merge / a far-end collapse takes from the oldest digit, as measured once each (check)


def parse(line):
    a = line.split()
    if len(a) < 4 or not a[0].isdigit() or not a[1].isdigit():
        return None
    dig = []
    for tok in a[2:-2]:
        r, w = tok[1:].split(']')
        dig.append((w, int(r)))
    return int(a[0]), int(a[1]), dig


def drain(j):
    return 2 if j == 0 else 3 ** (j + 1)


def start_state(m):
    """(steps, digits from the far end, number of digits that obey the drain law)"""
    (_, _, d0), (_, T1, d1) = [parse(l) for l in open(os.path.join(DATA, 'margins_start_%s.txt' % m))]
    assert d0[0] == ('b2_3', 0) and d1[0] == ('b2_3', 0)
    pa, a = [r for _, r in d0[1:]], [r for _, r in d1[1:]]
    k = 0
    while k < len(a) and k < len(pa) and pa[k] - a[k] == drain(k):
        k += 1
    return T1, a, k


def fmt(x):
    if x is None:
        return '-'
    x = F(x)
    if abs(x) < 10 ** 9:
        return str(x) if x.denominator == 1 else '%.2f' % float(x)
    return '%.4e' % float(x)


def run(a, tmax=None, c_mid=0, c_far=0, far_extra=F(4, 3), nev=None):
    """The lifetime model.  Returns (t, digits left, their ids, events).  Each event: t (cycles), kind 'far' or
    'mid', place k, id of the digit, margin (older neighbour), the two runs beyond it (for py/cascade.py) and, for a
    far-end collapse, the run of the digit that becomes the oldest."""
    a = [F(x) for x in a]
    gid = list(range(len(a)))
    t, ev = F(0), []
    while a and (nev is None or len(ev) < nev):
        life = [a[j] / drain(j) for j in range(len(a))]
        k = min(range(len(a)), key=lambda j: life[j])
        dt = life[k]
        if tmax is not None and t + dt > tmax:
            dt = tmax - t
            a = [a[j] - drain(j) * dt for j in range(len(a))]
            return tmax, a, gid, ev
        a = [a[j] - drain(j) * dt for j in range(len(a))]
        t += dt
        if k == 0:
            ev.append(dict(t=t, kind='far', k=0, g=gid[0], margin=None, beyond=(),
                           heir=a[1] if len(a) > 1 else None, n=len(a)))
            del a[0], gid[0]
            if a:
                # the far end's transient (the left-over end counter goes round once more) costs every newer digit
                # 4/3 cycle of drain (fitted on the twin's collapse at 1.0e192, see check)
                a = [a[j] - drain(j) * far_extra if j else a[0] + c_far for j in range(len(a))]
            continue
        if k == len(a) - 1:
            ev.append(dict(t=t, kind='open', k=k, g=gid[k], margin=a[k - 1], beyond=tuple(a[max(0, k - 3):k - 1][::-1]),
                           heir=None, n=len(a)))
            return t, a, gid, ev
        ev.append(dict(t=t, kind='mid', k=k, g=gid[k], margin=a[k - 1], beyond=tuple(a[max(0, k - 3):k - 1][::-1]),
                       heir=None, n=len(a), merged=(gid[k - 1], gid[k + 1])))
        a[k - 1] = a[k - 1] + a[k + 1] + c_mid
        del a[k:k + 2], gid[k:k + 2]
    return t, a, gid, ev


def itinerary(m, show_all=False):
    T0, a, k = start_state(m)
    lg = math.log10(T0)
    print('%s: start at %.4e steps (far end [0]b2_3), %d digits, the oldest %d obey the drain law' % (m, T0, len(a), k))
    print('t = cycles from the start; steps ~ 10^(%.1f + 0.954 t), a rough guide (cycles near collapses are shorter)' % lg)
    _, _, _, ev = run(a[:k], c_mid=C_MID, c_far=C_FAR)
    mids = [e for e in ev if e['kind'] != 'far']
    print('%d collapses until all %d digits are gone: %d at the far end, %d in the middle' % (len(ev), k, len(ev) - len(mids), len(mids)))
    print('%4s %22s %12s %5s %6s %12s  %s' % ('#', 't (cycles)', 'log10 steps', 'kind', 'place', 'margin', 'next runs beyond / new oldest'))
    for i, e in enumerate(ev):
        if not show_all and e['kind'] == 'far' and i >= 12 and i < len(ev) - 3:
            continue
        tf = float(e['t'])
        extra = ('new oldest %s' % fmt(e['heir'])) if e['kind'] == 'far' else ' '.join(fmt(x) for x in e['beyond']) or 'far end'
        print('%4d %22s %12.4g %5s %6d %12s  %s' % (i + 1, fmt(e['t']) if tf < 1e9 else '%.4e' % tf, lg + LOG9 * tf,
                                                    e['kind'], e['k'], fmt(e['margin']), extra))
    if not show_all:
        print('     (far-end collapses 13 to %d left out; --all lists them)' % (len(ev) - 3))
    ms = sorted(mids, key=lambda e: e['margin'])
    print('margins of the middle collapses, smallest first: %s' % ', '.join(fmt(e['margin']) for e in ms))
    heirs = [e['heir'] for e in ev if e['kind'] == 'far' and e['heir'] is not None]
    if heirs:
        print('far-end collapses: the digit that becomes the oldest has at least %s blocks' % fmt(min(heirs)))
    return ev


def check(m):
    bad = 0
    T0, a, k = start_state(m)
    # 1. drain law over the long stretch from the 6.1e135 / 5.0e137 state to the start state
    lines = [l for l in open(os.path.join(DATA, '%s_lean_last.txt' % m)) if parse(l)]
    _, T1, d1 = parse(lines[-1])
    assert d1[0] == ('b2_3', 0)
    b = [r for _, r in d1[1:]]
    nb = len(b) - 12                # the low system (about 12 digits) is left out
    best = None
    for cyc in range(1, 400):       # number of cycles between the two states
        t, am, gid, ev = run(b[:nb], tmax=F(cyc))
        if len(am) > 20 and all(am[i] == a[i] for i in range(1, len(am))):
            best = (len(ev), cyc, t, am, ev)
            break
    if best is None:
        print('%s: no fit of the drain law between %.3e and %.3e' % (m, T1, T0))
        return 1
    shift, cyc, t, am, ev = best
    print('%s: %.4e -> %.4e steps is %d cycles; the model, run from the first state, gives digits 1..%d of the second '
          'exactly; far-end collapses in between: %d%s; oldest digit: model %s, run %d' % (
              m, T1, T0, cyc, len(am) - 1, shift,
              ' (at t = %s, the oldest then had %s blocks)' % (fmt(ev[0]['t']), fmt(ev[0]['heir'])) if ev else '',
              fmt(am[0]), a[0]))
    # 2. the start state against the last checkpoint of the long run (mid-cycle, so within one cycle's drain)
    _, Tc, dc = parse(open(os.path.join(DATA, 'margins_ckpt_%s.txt' % m)).read())
    c = [r for w, r in dc if w in ('Z', 'O', 'T')]
    best = None
    for tt in range(1, 80):
        t, am, gid, ev = run(a[:k], tmax=F(tt))
        if len(am) < 8:
            break
        d = [(c[i] - am[i]) / drain(i) for i in range(1, 8)]
        if all(-1 <= x <= 1 for x in d):
            best = (tt, am, gid, ev)
            break
    if best is None:
        print('%s: the checkpoint at %.3e is not matched by the model' % (m, Tc))
        return 1
    tt, am, gid, ev = best
    span = min(len(am), len(c)) - 1
    while span > 1 and not (-1 <= (c[span] - am[span]) / drain(span) <= 1):
        span -= 1
    print('%s: checkpoint at %.4e steps = model at t ~ %d cycles; digits 1..%d agree within one cycle of drain; '
          'collapses passed on the way: %s; oldest: model %s, run %d (the merge constant)' % (
              m, Tc, tt, span, ', '.join('%s at t=%s margin %s' % (e['kind'], fmt(e['t']), fmt(e['margin'])) for e in ev) or 'none',
              fmt(am[0]), c[0]))
    if m == 'b1':
        # 3. b1's middle collapse at 2.2e228 (margin 47) and the state after it, from the long run's log
        e = ev[0]
        good = e['kind'] == 'mid' and e['k'] == 1 and e['margin'] == 47 and e['t'] == 3
        bad += not good
        print('b1: first collapse in the model: %s collapse of digit %d at t = %s with margin %s (the run: 47 blocks '
              'beside it at 2.2e228 steps, 3 cycles after the start) %s' % (e['kind'], e['k'], fmt(e['t']), fmt(e['margin']), 'OK' if good else 'MISMATCH'))
        logged = [2260, 13230, 59427, 237384, 889353]     # data/b1_lean6.log, [0]b2_3 at 8.642751e236 steps
        t, am, gid, ev = run(a[:k], tmax=F(15))
        good = [int(x) for x in am[1:5]] == logged[1:]
        bad += not good
        print('b1: after the merge, at [0]b2_3 of 8.64e236 steps the run has %s; the model at t = 15 has %s %s; '
              'the merged oldest digit: model %s, run %d, so the merge took %s blocks' % (
                  logged, [fmt(x) for x in am[:5]], 'OK' if good else 'MISMATCH', fmt(am[0]), logged[0], fmt(logged[0] - am[0])))
    return bad


def lifetimes(m):
    _, Tc, dc = parse(open(os.path.join(DATA, 'margins_ckpt_%s.txt' % m)).read())
    c = [r for w, r in dc if w in ('Z', 'O', 'T')]
    print('%s at %.4e steps: lifetimes l_j = a_j / drain(j) in cycles (mid-cycle, so within 1)' % (m, Tc))
    out = []
    for j, r in enumerate(c):
        out.append('%d:%.1f' % (j, r / drain(j)))
    for i in range(0, len(out), 12):
        print('  ' + ' '.join(out[i:i + 12]))


if __name__ == '__main__':
    cmd, m = sys.argv[1], sys.argv[2]
    if cmd == 'itinerary':
        itinerary(m, '--all' in sys.argv)
    elif cmd == 'check':
        sys.exit(1 if check(m) else 0)
    elif cmd == 'lifetimes':
        lifetimes(m)
