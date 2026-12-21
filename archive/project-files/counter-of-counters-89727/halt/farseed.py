"""Far seeds after the transient zone: for every real overflow left form x every body prefix of M groups over the
passing deep alphabet x T random tails, run past the excursion until the first pass at which every group from far
index KF on (up to the 3 nearest) lies in D; record the far-KF window then (seed for farD.py). usage: M T MAXP KF"""
import sys, random, collections, itertools
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted
from group_pass import fmt
M, T, MAXP, KF = map(int, sys.argv[1:5])
D = {(2,1),(2,2),(2,3),(2,5),(3,4),(3,5),(3,7),(4,3)}
REALL = [[(2, 6), (4, 3)], [(2, 5), (2, 3), (4, 3)], [(2, 6), (3, 5), (3, 6)], [(2, 5), (2, 3), (3, 5), (3, 3)]]
ALPHA = [(2, 2), (2, 3), (2, 5), (3, 5), (4, 3)]
rnd = random.Random(7); stats = collections.Counter(); seeds = collections.Counter(); when = []
for form in REALL:
    for pre in itertools.product(ALPHA, repeat=M):
        for t in range(T):
            tail = []; w = rnd.randint(1, 4)
            while len(tail) < 400:
                tail.append(rnd.choice(ALPHA[1:])); tail += [(2, 2)] * w; w = min(64, w * 2 + rnd.randint(-1, 1))
            gs = list(reversed(list(form) + list(pre) + tail)) + [(1, 4)]; Y = [Blank()]; res = 'maxpass'
            try:
                for k in range(MAXP):
                    r = G.core(gs)
                    if r[0] == 'ok': gs, Y, st = G.end_transition(r[1], Y)
                    elif r[0] == 'overflow':
                        if k > 1: res = 'overflow before clean'; break
                        _, pre_, g = r; gs, Y, st = G.overflow(pre_, g, Y)
                    elif r[0] == 'Eend':
                        _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
                        ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
                    else: res = 'stuck'; break
                    if k > 2 and G.is_normal(Y) and len(gs) > KF + 3:
                        far = list(reversed(gs))
                        if all(x in D for x in far[KF:len(far) - 3]):
                            res = 'clean'; seeds[fmt(far[:KF])] += 1; when.append(k); break
            except Halted: res = 'HALT'
            stats[res] += 1
print(dict(stats)); print('clean at pass: max', max(when) if when else None, 'median', sorted(when)[len(when)//2] if when else None)
print('far-%d seeds:' % KF, dict(seeds))
open('farseed_K%d.txt' % KF, 'w').write('\n'.join(seeds) + '\n')
