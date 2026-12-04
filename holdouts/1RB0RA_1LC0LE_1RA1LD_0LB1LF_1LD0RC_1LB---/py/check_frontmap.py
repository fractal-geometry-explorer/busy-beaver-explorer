"""Checks of the front map (py/frontmap.py).

    python3 check_frontmap.py exact [E]     the exact accelerated run to 10^E steps (default 1000, about 3 minutes):
                                            every phase start is read off the tape; every transition that is not a
                                            level reset must follow the front map (mode, parameter, y and L1 exactly),
                                            and the hybrid run must reproduce every phase start
    python3 check_frontmap.py synth [Y0]    1,107 constructed phase starts (N with p = 2..40, E with k = -1..19,
                                            y = Y0..Y0+26), each run exactly to the next phase start
    python3 check_frontmap.py deep N        the hybrid run for N phases; prints the last state (60,000 phases:
                                            about 25 minutes, y has 13,566 digits)
    python3 check_frontmap.py resets [N]    every distinct state just before a level reset in the first N hybrid phases
                                            (default 12,000: 238 states), rerun exactly with the front y replaced by
                                            each of 1000..1026 until the run is back to a phase with room; any halt
                                            is printed (about 15 minutes)
    python3 check_frontmap.py levels [N]    the hybrid run with the level-reset rules for N phases (default 20,000),
                                            the exact machine also run on every phase near or at a reset, which
                                            must agree with the rules; counts the cascades the rules do not decide
    python3 check_frontmap.py ldeep [N]     the same run without the extra exact phases (default 300,000 phases, two
                                            minutes; 800,000 phases take six minutes, y has 180,297 digits)
    python3 check_frontmap.py lsynth [Y0]   3,240 constructed level states (N with p = 2..20, E with k = -1..8, y =
                                            Y0..Y0+8, L1 b = 0..5, L2 b = 0, 1 or larger), three phases each by
                                            the rules and exactly
    python3 check_frontmap.py h2 [N]        the front map with residues only (bbtools.towerres): the precision a run
                                            of N phases needs
"""
import json
import sys
import time

import frontmap as F
from bbtools.cycles import Accelerator, snapshot
from bbtools.macro import MacroRun


def exact(E):
    N = 10 ** E
    a = Accelerator(MacroRun(F.M, 3))
    r = a.run_
    starts = []
    while r.steps < N and not r.halted:
        if not r.step():
            break
        ps = F.phase_start(r)
        if ps is not None:
            starts.append(F.classify(*ps))
        if a.sample(r):
            s = snapshot(r)
            h = a.hist.pop(s.key(), [])
            a.hist[s.key()] = h
            h.append(s)
            del h[:-3]
            a.jump(limit=N)
    print(f"exact run: {'HALTED' if r.halted else 'no halt'} at {len(str(r.steps)) - 1}-digit step count, "
          f"{len(starts)} phase starts")
    ok = resets = 0
    for x, y in zip(starts, starts[1:]):
        if x[0] in 'NE' and y[0] in 'NE':
            p = F.step(x[0], x[1], x[2])
            t = p[3]
            if y[3] == [x[3][0] + 2 * t, x[3][1] - 2 * t]:
                assert y[:3] == list(p[:3]), (x[:4], y[:4], p)
                ok += 1
                continue
        resets += 1
    print(f"front map: {ok} transitions follow it exactly; {resets} are level resets (not decoded)")
    i0 = next(i for i, s in enumerate(starts) if s[:4] == F.START[:4] and s[4] == F.START[4])
    n = 0
    for (i, src, st), want in zip(F.hybrid(F.START, len(starts) - i0 - 1), starts[i0 + 1:]):
        assert st == want, (i, st[:4], want[:4])
        n += 1
    print(f"hybrid run: reproduces all {n} phase starts after step 58,427")


def synth(y0):
    L1, L2 = (30, 30), 'W12 11 V2 W2 11 V2 W2 11100 W2 1110011'
    acc, n = None, 0
    for mode, pars in (('N', range(2, 42, 2)), ('E', range(-1, 20))):
        for par in pars:
            for y in range(y0, y0 + 27):
                st = [mode, par, y, list(L1), L2]
                if acc is None:
                    acc = Accelerator(F.build(st))
                got = F.tm_next(st, acc)[0]
                p = F.step(mode, par, y)
                want = [p[0], p[1], p[2], [L1[0] + 2 * p[3], L1[1] - 2 * p[3]], L2]
                assert got == want, (st[:4], got[:4], want[:4])
                n += 1
    print(f"{n} constructed phase starts: all follow the front map")


def deep(n):
    t0 = time.time()
    tm = 0
    for i, src, st in F.hybrid(F.START, n):
        tm += src == 'tm'
        if src == 'HALT':
            print('HALT', i, F.summary(st))
            return
    print(json.dumps(dict(phases=n, resets_run_exactly=tm, seconds=round(time.time() - t0), **F.summary(st))))


def resets(n, y0=1000, m=27):
    pre, prev = set(), None
    for i, src, st in F.hybrid(F.START, n):
        if src == 'tm' and prev is not None and prev[0] in 'NE':
            pre.add((prev[0], prev[1], tuple(prev[3]), prev[4]))
        prev = st
    runs = halts = 0
    for mode, par, L1, rest in sorted(pre, key=str):
        acc = None
        for y in range(y0, y0 + m):
            st = [mode, par, y, list(L1), rest]
            for _ in range(8):
                if acc is None:
                    acc = Accelerator(F.build(st))
                res = F.tm_next(st, acc, maxmacro=3 * 10 ** 6)
                runs += 1
                if res[0] in ('HALT', 'LIMIT'):
                    halts += res[0] == 'HALT'
                    print(res[0], mode, par, L1, rest, 'y =', y, flush=True)
                    break
                st = res[0]
                if st[0] in 'NE' and st[3][1] >= 6:
                    break
    print(f"{len(pre)} distinct pre-reset states x {m} values of y: {runs} exact runs, {halts} halts")


def h2(n):
    from bbtools.towerres import TNum, levels

    def stp(i, s):
        mode, par, y = s
        mode, par = mode.exact, par.exact - 1         # the parameter is stored + 1 (k = -1 is stored as 0)
        rho = y.mod(3)                                # needs one more 3-adic digit at every phase
        q = y.floordiv(3)

        def grow(z):                                  # y' >= y once y >= 18p + 48: keep the size bound
            if not z.is_exact() and not y.is_exact() and (y.lvl, y.lo) > (z.lvl, z.lo):
                z.lvl, z.lo = y.lvl, y.lo
            return z
        if mode == 0:                                 # N(p, y), p = par
            if rho == 0:
                return (TNum.of(0), TNum.of(par + 3), grow(q * TNum.of(4)))
            if rho == 2:
                return (TNum.of(0), TNum.of(par + 3), grow(q * TNum.of(4) + TNum.of(2)))
            return (TNum.of(1), TNum.of(par // 2), grow(grow(q * TNum.of(4)).sub(6 * par + 16)))
        r = (rho - par) % 3                           # E(k, y), k = par
        c = {0: 156, 1: 154, 2: 104}[r] + 64 * par
        z = grow(q * TNum.of(8) + TNum.of((8 * rho + c) // 3))
        return (TNum.of(0), TNum.of(3), z) if r < 2 else (TNum.of(1), TNum.of(0), z)

    TNum.BIG = 10 ** 6
    exact = (0, 3, 72)
    for k in range(1, n + 1):                         # the same map on exact integers, for comparison
        m, p, y = exact
        if m == 0:
            nx = F.step('N', p - 1, y)
        else:
            nx = F.step('E', p - 1, y)
        exact = (0 if nx[0] == 'N' else 1, nx[1] + 1, nx[2])
    for k in sorted({10, 20, 40, n}):
        states, prec = levels(stp, (TNum.of(0), TNum.of(3), TNum.of(72)), k, prec={2: 1, 3: 1}, grow=2,
                              max_prec=1 << 14)
        print(f"{k:4d} phases from N(2, 72): the residue run needed y mod 3^{prec[3]}")
    print(f"exact: after {n} phases y has {F.digits(exact[2])} digits "
          f"({exact[2].bit_length() / 1.585:.0f} 3-adic digits)")


def levels(n, check=True, rule=None):
    t0, c = time.time(), {}
    for i, src, ls, tm in F.lhybrid(F.START, n, check=check, rule=rule):
        c[src] = c.get(src, 0) + 1
        if src == 'HALT':
            print('HALT', i)
            return
    print(json.dumps(dict(phases=n, by_rules=c.get('map', 0), resets_checked_exactly=c.get('checked', 0),
                          undecided_run_exactly=c.get('tm', 0), seconds=round(time.time() - t0),
                          ydigits=F.digits(ls[2]), L=ls[3][:4])))


def lsynth(y0):
    import random
    random.seed(1)
    tail = F.parse_levels('W2 11100 W2 1110011')
    n = 0
    for mode, pars in (('N', range(2, 22, 2)), ('E', range(-1, 9))):
        for par in pars:
            for y in range(y0, y0 + 9):
                for b, b2 in [(b, b2) for b in range(6) for b2 in (0, 1, None)]:
                    b2 = random.randint(2, 9) if b2 is None else b2
                    L = [(random.randint(14, 40), b), (random.randint(8, 20), b2), (6, 4)]
                    ls = (mode, par, y, L + tail[0], tail[1])
                    tm = F.state_of(ls)
                    for _ in range(3):
                        ls = F.lstep(ls)
                        tm = F.tm_next(tm)[0]
                        got = F.level_state(tm)
                        if got is None:
                            assert tm[2] == ls[2] and (tm[1] == 0 or (ls[0], ls[1]) == ('N', tm[1])), (mode, par, y)
                        else:
                            assert got[:3] == ls[:3] and got[3] == ls[3], (mode, par, y, L, got[:4], ls[:4])
                    n += 1
    print(f"{n} constructed level states: three phases each follow the level rules")


def dcount(n):
    """The counter D alone: n carries into L2 by the carry rule; every carry that resets L2 is also run exactly
    (with L1 and the front put back in front), and carries the rule leaves open are run exactly."""
    import carry as C
    ls = F.level_state(F.START)
    E, tail = ls[3][1:], ls[4]
    t0, nchk, ends = time.time(), 0, []
    for k in range(n):
        r = C.rulecarry(E, tail)
        if r is None or E[0][1] < 2:
            t = C.tmcarry(E, tail)
            assert t is not None, ('halt or no phase end', k, E, tail)
            if r is not None:
                assert C.lbits(*r) == C.lbits(*t), ('carry rule disagrees', k, E, tail, r, t)
                nchk += 1
            else:
                ends.append(k)
            r = t
        E, tail = r
    print(json.dumps(dict(carries=n, resets_of_L2_checked_exactly=nchk, end_of_tape_events_run_exactly=ends,
                          levels=len(E), L2=E[0], seconds=round(time.time() - t0))))


def ddet(n=400000, picks=40):
    """D does not depend on the front: states of D met in a run of D alone, each behind 36 fronts, run exactly."""
    import random
    import carry as C
    ls = F.level_state(F.START)
    E, tail = ls[3][1:], ls[4]
    random.seed(5)
    states = []
    for k in range(n):
        if E[0][1] < 2 and random.random() < 0.05:
            states.append((list(E), tail))
        E, tail = C.rulecarry(E, tail) or C.tmcarry(E, tail)
    t0, bad = time.time(), 0
    for E, tail in states[:picks]:
        res = set()
        for mode, par in (('N', 2), ('N', 8), ('E', -1), ('E', 3)):
            for y in (300, 301, 302):
                for A, b in ((40, 0), (41, 1), (60, 2)):
                    tm = F.state_of((mode, par, y, [(A, b)] + E, tail))
                    for _ in range(6):
                        tm = F.tm_next(tm)[0]
                        g = F.level_state(tm)
                        if g is not None and g[3][0][1] >= 10 and g[3][0][0] <= 12:
                            break
                    res.add(C.lbits(g[3][1:], g[4]))
        bad += len(res) > 1
    print(json.dumps(dict(states=min(picks, len(states)), fronts_each=36, depending_on_the_front=bad,
                          seconds=round(time.time() - t0))))
    assert bad == 0


def gadget():
    import carry as C
    shapes = C.gadget_closure()
    print(f'{len(shapes)} shapes of the end of the tape, closed under every input sequence')


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'exact'
    arg = int(sys.argv[2]) if len(sys.argv) > 2 else None
    {'exact': lambda: exact(arg or 1000), 'synth': lambda: synth(arg or 300),
     'deep': lambda: deep(arg or 12000), 'resets': lambda: resets(arg or 12000),
     'h2': lambda: h2(arg or 60),
     'levels': lambda: levels(arg or 20000),
     'ldeep': lambda: levels(arg or 300000, check=False), 'lsynth': lambda: lsynth(arg or 300),
     'lfull': lambda: levels(arg or 60000, rule=__import__('carry').lstep_full),
     'lfdeep': lambda: levels(arg or 800000, check=False, rule=__import__('carry').lstep_full),
     'ddet': lambda: ddet(),
     'dcount': lambda: dcount(arg or 100000), 'gadget': gadget}[cmd]()
