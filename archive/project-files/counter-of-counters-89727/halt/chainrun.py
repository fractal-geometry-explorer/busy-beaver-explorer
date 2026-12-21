"""Run random real-form overflow tapes through SEVERAL overflows in the macro. At each overflow record the slot and
the set of body groups outside the real alphabet. usage: chainrun.py SEED N MAXP"""
import sys, random, collections, time
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted
from group_pass import fmt
rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); MAXP = int(sys.argv[3])
REALL = [[(2, 6), (4, 3)], [(2, 5), (2, 3), (4, 3)], [(2, 6), (3, 5), (3, 6)], [(2, 5), (2, 3), (3, 5), (3, 3)]]
BODY = [(2, 5), (4, 3), (2, 3), (3, 5)]
REAL = {(1,3),(1,4),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),(3,6),(3,7),(4,3),(5,1),(5,2),(6,5),(6,8),(6,9),(7,5)}
for t in range(N):
    far = list(rnd.choice(REALL)); w = rnd.randint(1, 3)
    for i in range(rnd.randint(2, 8)):
        far.append(rnd.choice(BODY)); far += [(2, 2)] * w; w = max(1, w * 2 + rnd.randint(-1, 1))
    gs = list(reversed(far)) + [(1, 4)]; Y = [Blank()]
    ovs = []; status = 'maxpass'; t0 = time.time()
    try:
        for k in range(MAXP):
            r = G.core(gs)
            if r[0] == 'ok': gs, Y, st = G.end_transition(r[1], Y)
            elif r[0] == 'overflow':
                _, pre, g = r
                odd = sorted(set('%d.%d' % x for x in pre if x not in REAL))
                ovs.append((k, fmt(list(reversed(gs))[:3]), len(gs), ' '.join(odd)))
                gs, Y, st = G.overflow(pre, g, Y)
            elif r[0] == 'Eend':
                _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
                ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
            else: status = 'stuck'; break
    except Halted: status = 'HALT at pass %d' % k
    except Exception as e: status = type(e).__name__
    print(t, status, 'len', len(gs), '%.0fs' % (time.time() - t0), 'overflows:', ovs, flush=True)
