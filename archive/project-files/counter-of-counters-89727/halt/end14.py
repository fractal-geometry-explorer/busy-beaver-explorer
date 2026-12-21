"""Excursions that end with leftmost 1.4: which groups outside the real alphabet are in the counter at excursion end,
and are they still there at the next overflow? usage: end14.py SEED N MAXP"""
import sys, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted
from group_pass import fmt
rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); MAXP = int(sys.argv[3])
REALL = [[(2, 6), (4, 3)], [(2, 5), (2, 3), (4, 3)], [(2, 6), (3, 5), (3, 6)], [(2, 5), (2, 3), (3, 5), (3, 3)]]
BODY = [(2, 5), (4, 3), (2, 3), (3, 5)]
REAL = {(1,3),(1,4),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),(3,6),(3,7),(4,3),(5,1),(5,2),(6,5),(6,8),(6,9),(7,5)}
def normal(Y):
    s = G.ystr(Y); return s == '_' or (s.endswith('_') and s[:-1] == '01' * (len(s[:-1]) // 2))
C = collections.Counter(); OD = collections.Counter(); ATOV = collections.Counter(); n14 = 0
for t in range(N):
    far = list(rnd.choice(REALL)); w = rnd.randint(1, 3)
    for i in range(rnd.randint(0, 8)):
        far.append(rnd.choice(BODY)); far += [(2, 2)] * w; w = max(1, w * 2 + rnd.randint(-1, 1))
    gs = list(reversed(far)) + [(1, 4)]; Y = [Blank()]; started = False; endk = None; is14 = False; res = 'maxpass'
    try:
        for k in range(MAXP):
            r = G.core(gs)
            if r[0] == 'ok': gs, Y, st = G.end_transition(r[1], Y)
            elif r[0] == 'overflow':
                if endk is not None:
                    res = 'overflow'; ATOV[(is14, ' '.join(sorted(set('%d.%d' % x for x in r[1] if x not in REAL))))] += 1; break
                _, pre, g = r; gs, Y, st = G.overflow(pre, g, Y)
            elif r[0] == 'Eend':
                _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
                ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
            else: res = 'stuck'; break
            if not normal(Y): started = True
            elif started and endk is None:
                endk = k; is14 = gs[-1] == (1, 4)
                if is14:
                    n14 += 1
                    for i, x in enumerate(gs):
                        if x not in REAL: OD[('%d.%d' % x, 'near' if i < 6 else 'far' if i >= len(gs) - 6 else 'mid')] += 1
    except Halted: res = 'HALT'
    C[(res, is14)] += 1
print(dict(C)); print('excursions ending at 1.4:', n14)
print('odd groups at end (group, position):', dict(OD))
print('odd groups at next overflow (ended-at-1.4?, groups):', dict(ATOV))
