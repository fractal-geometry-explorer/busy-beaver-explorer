import sys, time
from driver import *
from collections import Counter
import os
DEBUG = os.environ.get('BJDEBUG')
PARAMS = [(a, b, wL, wR) for a in (1, 2, 3, 4) for b in (1, 2, 3, 4, 5, 6, 7) for wL, wR in ((12, 12), (24, 24), ('c', 'c'))]
def norm(tape):
    s = tape.string(); lo = tape.lo()
    a = 0
    while a < len(s) and s[a] == '0' and lo + a < tape.pos: a += 1
    b = len(s)
    while b > 0 and s[b-1] == '0' and lo + b - 1 > tape.pos: b -= 1
    return lo + a, s[a:b]
def escalate(tape, h, P):
    tc = 4096; j = None; T0 = tc
    while T0 >= tc and tc < 10**300:
        tc = tc ** 2
        try: j2 = try_jump(tape, h, *P, tc)
        except Anom: break
        if not j2: break
        j = j2; T0 = j['T']
    if j is None:
        try: j = try_jump(tape, h, *P, 4096)
        except Anom: j = None
    return j
def load(line):
    p = line.split(); tape = Tape(); tape.e1log = []
    t, lo, pos, st, e1, s = int(p[1]), int(p[2]), int(p[3]), p[4], int(p[5]), p[6]
    for i, ch in enumerate(s):
        if ch == '1': tape.set(lo + i, 1)
    tape.t = t; tape.pos = pos; tape.st = ord(st) - 65; tape.e1 = e1
    return tape
def main(tmax, log, direct=200000, checks=(), start=None, out=None, state=None, stop=None, deadline=None):
    if start: tape = load(start)
    else:
        tape = Tape(); tape.e1log = []
        tape.run(direct)
    t0 = time.time(); njump = 0; lastP = None; laststeps = 0
    if state: njump, lastP, laststeps = state['njump'], state['lastP'], state['laststeps']
    if out is None: out = open(log, 'w')
    while tape.t < tmax:
        if stop and stop(tape, dict(njump=njump, lastP=lastP, laststeps=laststeps)): return tape
        cnt = Counter(); bs = BndStats(); import driver; driver.BS = bs
        def cb(tp): cnt[(tp.pos, tp.st)] += 1; bs(tp)
        r = tape.run(direct, stop=cb)
        if r == 'HALT':
            for (te, pe, ctx) in tape.e1log: print('E1 t=%d fromleft=%d %s' % (te, pe, ctx), file=out)
            print('HALT at', tape.t, file=out, flush=True); tape.halted = True; return tape
        print('R t=%d' % tape.t, file=out, flush=True)
        (h, s0), _ = cnt.most_common(1)[0]
        params = list(PARAMS)
        others = [p for (p, q), c in cnt.most_common(40) if abs(p - h) > 6]
        if others:
            h2 = others[0]
            if 0 < h2 - h < 80:
                params += [(a, h2 - h + b, wL, wR) for a in (1, 2, 3, 4) for b in (1, 2, 3, 4, 5, 6, 7) for wL, wR in ((12, 12), (24, 24), ('c', 'c'))]
            elif 0 < h - h2 < 80:
                params += [(h - h2 + a, b, wL, wR) for a in (1, 2, 3, 4) for b in (1, 2, 3, 4, 5, 6, 7) for wL, wR in ((12, 12), (24, 24), ('c', 'c'))]
        if tape.run(10**6, stop=lambda tp: tp.pos == h and tp.st == s0) == 'HALT':
            print('HALT at', tape.t, file=out, flush=True); tape.halted = True; return tape
        best = None; cands = []
        if lastP is not None:
            j = escalate(tape, h, lastP)
            if j and j['steps'] > 1000 * direct and j['steps'] * 4 > laststeps:
                best = j; bp = lastP
        for P in ([] if best else params):
            if deadline and time.time() > deadline: break
            _t = time.time()
            try: j = try_jump(tape, h, *P, 4096)
            except Anom: continue
            finally:
                if DEBUG: print('grid', P, round(time.time() - _t, 2), file=sys.stderr, flush=True)
            if j: cands.append((j['T'], j['steps'], P))
        cands.sort(key=lambda x: (x[0], x[2][2] == 'c', x[1]), reverse=True)
        for T0, _, P in cands[:5]:
            if deadline and time.time() > deadline: break
            j = escalate(tape, h, P)
            if j and (best is None or j['steps'] > best['steps']): best = j; bp = P
        if not best:
            print('N t=%d hub=%d no jump (%d cands) %.1fs' % (tape.t, h, len(cands), time.time()-t0), file=out, flush=True)
        if best:
            if tape.t + best['steps'] > tmax:
                break
            for (te, pe, ctx) in tape.e1log: print('E1 t=%d fromleft=%d %s' % (te, pe, ctx), file=out)
            tape.e1log = []
            print('JE1 %d' % best['e1'], file=out)
            apply(tape, best); njump += 1; lastP = bp; laststeps = best['steps']
            print('J %d t=%d (%.3e) +%.3e hub=%d params=%s e1=%d lo=%d hi=%d %.1fs' % (njump, tape.t, tape.t, best['steps'], h, bp, tape.e1, tape.lo(), tape.hi(), time.time()-t0), file=out, flush=True)
            lo, st = norm(tape); print('T %d %d %d %s %d %s' % (tape.t, lo, tape.pos, sname(tape.st), tape.e1, st), file=out, flush=True)
        for c in checks:
            pass
    return tape
def wallstop(seconds):
    t0 = time.time()
    return lambda tape, state: time.time() - t0 > seconds
if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser(description='block-cycle accelerator for any two-symbol machine')
    ap.add_argument('machine'); ap.add_argument('tmax', type=float); ap.add_argument('log')
    ap.add_argument('start', nargs='?', help='a log or tape file; continue from its last T line')
    ap.add_argument('--watch', default=None, help="transitions to log as near misses, e.g. 'E1' (default: all into a halting state)")
    ap.add_argument('--wall', type=float, default=None, help='stop after this many seconds (checked between jumps)')
    a = ap.parse_args()
    set_machine(a.machine, a.watch)
    st = None
    if a.start: st = [l for l in open(a.start) if l.startswith('T ')][-1]
    main(a.tmax, a.log, start=st, stop=wallstop(a.wall) if a.wall else None,
         deadline=time.time() + a.wall if a.wall else None)
