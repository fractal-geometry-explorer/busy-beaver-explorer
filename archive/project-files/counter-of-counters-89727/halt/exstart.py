"""Excursion start, exhaustive-ish: random overflow tapes (the 4 real overflow left forms + random PASSING bodies,
wide W-run variety), double overflow + excursion + up to EXTRA passes after it. Per pass, 'reach' = how many groups
the non-core step (end_transition window w / Eend 2 / overflow all) touched. Record the far-K window right after the
last pass whose reach came within K of the far end; those are the seeds for farwin.py. usage: exstart.py SEED N MAXP K"""
import sys, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted, TouchContext
from group_pass import fmt
rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); MAXP = int(sys.argv[3]); K = int(sys.argv[4])
REALL = [[(2, 6), (4, 3)], [(2, 5), (2, 3), (4, 3)], [(2, 6), (3, 5), (3, 6)], [(2, 5), (2, 3), (3, 5), (3, 3)]]
BODY = [(2, 5), (2, 6), (4, 3), (2, 3), (3, 5), (3, 3), (3, 6), (2, 2)] if "WIDE" not in sys.argv else [(2, 5), (2, 6), (4, 3), (2, 3), (3, 5), (3, 3), (3, 6), (2, 2), (4, 2), (3, 2), (5, 3)]
def et(gs, Y):
    w = 2
    while True:
        win = gs[:w]; full = w >= len(gs)
        reading = G.gcells(list(reversed(win))) + [0, 1, 0]
        try:
            ng, Y2, st = G.local(reading, 2, Y, ctxleft=not full)
            return ng + gs[len(win):], Y2, min(w, len(gs)), len(ng)
        except TouchContext as e:
            if str(e) == 'L' and not full: w *= 2; continue
            raise
def normal(Y):
    s = G.ystr(Y); return s == '_' or (s.endswith('_') and s[:-1] == '01' * (len(s[:-1]) // 2))
NEAR = collections.Counter(); seeds = collections.Counter(); stats = collections.Counter(); lastv = []
for t in range(N):
    far = list(rnd.choice(REALL)); w = rnd.randint(1, 3)
    for i in range(rnd.randint(0, 10)):
        far.append(rnd.choice(BODY)); far += [(2, 2)] * w; w = max(1, w * 2 + rnd.randint(-2, 2))
    gs = list(reversed(far)) + [(1, 4)]
    Y = rnd.choice([[Blank()], [0, 1, 0, 1, Blank()], [0, 1, Blank()], [0, 1] * 4 + [Blank()]])
    Y0 = list(Y); status = 'maxpass'; started = False; ended = None; lastviol = None; win = None
    try:
        for k in range(MAXP):
            r = G.core(gs); n0 = len(gs)
            if r[0] == 'ok':
                gs1 = r[1]; gs, Y, reach, nnew = et(gs1, Y); far_touched = reach + K > len(gs1)
            elif r[0] == 'overflow':
                if ended is not None: status = 'next-overflow'; break
                _, pre, g = r; gs, Y, st = G.overflow(pre, g, Y); far_touched = True
            elif r[0] == 'Eend':
                _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
                ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]; far_touched = 2 + K > len(rr)
            else: status = 'stuck'; break
            if far_touched: lastviol = k; win = tuple(reversed(gs))[:K]
            if not normal(Y): started = True
            elif started and ended is None: ended = k
            if ended is not None and k >= ended and normal(Y): NEAR[(fmt(gs[:4]), G.ystr(Y))] += 1
    except Halted: status = 'HALT'
    except Exception as e: status = type(e).__name__
    stats[status] += 1
    if status == 'HALT': print('HALT tape far-first:', fmt(far), 'Y', G.ystr(Y0), 'pass', k)
    if win and status in ('maxpass', 'next-overflow'):
        seeds[fmt(list(win))] += 1; lastv.append((lastviol, ended))
print(dict(stats))
print('last far-touch pass vs excursion end (worst 10):', sorted(lastv, key=lambda x: x[0] - (x[1] or 0))[-10:])
print('after-end far touches:', sum(1 for a, b in lastv if b is not None and a > b), 'of', len(lastv))
print(len(seeds), 'distinct seeds')
open('exstart_seeds_%s.txt' % sys.argv[1], 'w').write('\n'.join(seeds) + '\n')
open('exstart_near_%s.txt' % sys.argv[1], 'w').write('\n'.join('%s|%s' % k for k in NEAR) + '\n'); print(len(NEAR), 'near states')
