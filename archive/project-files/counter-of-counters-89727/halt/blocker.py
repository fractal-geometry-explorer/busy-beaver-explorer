"""(blocker.py: L6 reduction check at excursion end; derived from oddfate.py)
L6 instrumentation: after each excursion ends, track every group outside the real alphabet by its index from the
far end, and record how it is first touched: 'pass' (a carry passes it -> Rs), 'turn' (it is the turning group),
'local' (the near-end step reaches it), 'overflow' (first touched by an overflow carry = survives). usage: SEED N MAXP"""
import sys, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted, TouchContext
from group_pass import fmt
rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); MAXP = int(sys.argv[3])
REALL = [[(2, 6), (4, 3)], [(2, 5), (2, 3), (4, 3)], [(2, 6), (3, 5), (3, 6)], [(2, 5), (2, 3), (3, 5), (3, 3)]]
BODY = [(2, 5), (4, 3), (2, 3), (3, 5)]
REAL = {(1,3),(1,4),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),(3,6),(3,7),(4,3),(5,1),(5,2),(6,5),(6,8),(6,9),(7,5)}
def normal(Y):
    s = G.ystr(Y); return s == '_' or (s.endswith('_') and s[:-1] == '01' * (len(s[:-1]) // 2))
def et(gs, Y):
    w = 2
    while True:
        win = gs[:w]; full = w >= len(gs)
        reading = G.gcells(list(reversed(win))) + [0, 1, 0]
        try:
            ng, Y2, st = G.local(reading, 2, Y, ctxleft=not full); return ng + gs[len(win):], Y2, min(w, len(gs))
        except TouchContext as e:
            if str(e) == 'L' and not full: w *= 2; continue
            raise
FATE = collections.Counter(); EX = []; halts = 0; PROP = collections.Counter(); BAD = []
for t in range(N):
    far = list(rnd.choice(REALL)); w = rnd.randint(1, 3)
    for i in range(rnd.randint(0, 8)):
        far.append(rnd.choice(BODY)); far += [(2, 2)] * w; w = max(1, w * 2 + rnd.randint(-1, 1))
    gs = list(reversed(far)) + [(1, 4)]; Y = [Blank()]; started = False; track = None
    try:
        for k in range(MAXP):
            r = G.core(gs); L = len(gs)
            if track is not None and r[0] in ('ok', 'Eend', 'overflow'):
                stopfar = L - 1 - len(r[1] if r[0] == 'overflow' else (r[2] if r[0] == 'ok' else [])) if r[0] != 'Eend' else L - 1
                # far index of the stop group (turning group); groups with far index > stopfar are passed
                for j in list(track):
                    if r[0] == 'overflow': FATE[('overflow', track[j])] += 1; EX.append((t, k, track[j])); del track[j]
                    elif j > stopfar: FATE[('pass', track[j])] += 1; del track[j]
                    elif j == stopfar: FATE[('turn', track[j])] += 1; del track[j]
            if r[0] == 'ok':
                gs1 = r[1]; gs, Y, reach = et(gs1, Y)
                if track is not None:
                    L1 = len(gs1)
                    for j in list(track):
                        if L1 - 1 - j < reach: FATE[('local', track[j])] += 1; del track[j]
            elif r[0] == 'overflow':
                if track is not None: break
                _, pre, g = r; gs, Y, st = G.overflow(pre, g, Y)
            elif r[0] == 'Eend':
                _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
                ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
            else: break
            if not normal(Y): started = True
            elif started and track is None:
                n = len(gs); far = list(reversed(gs))
                odd = [j for j, x in enumerate(far) if x not in REAL and G.isPass(x)]
                if far[0] == (1, 3): PROP['leftmost 1.3'] += 1
                elif not odd: PROP['no passing odd group'] += 1
                else:
                    blk = [j for j in range(1, len(far)) if not G.isPass(far[j])]
                    if blk and blk[0] < min(odd): PROP['blocker at far index %d (%s)' % (blk[0], fmt([far[blk[0]]]))] += 1
                    else: PROP['VIOLATED'] += 1; BAD.append(fmt(far[:8]))
                break
    except Halted: halts += 1
    if track:
        for j in track: FATE[('alive at end', track[j])] += 1
print('halts', halts); print(dict(PROP)); print('violations', BAD[:10])
for k, v in sorted(FATE.items()): print(k, v)
print('survived to overflow:', EX[:10])
