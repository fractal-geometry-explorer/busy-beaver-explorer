
import sys, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
from group_macro import core, end_transition, overflow, local, gcells, ystr, Blank
from bbtools.symtm import Halted
rnd = random.Random(int(sys.argv[1])); alpha = [(p, q) for p in range(2, 7) for q in (1, 3, 4, 5, 7, 10)]
halts = 0
for t in range(int(sys.argv[2])):
    gs = []
    for i in range(rnd.randint(1, 6)):
        gs.append(rnd.choice(alpha)); gs += [(2, 2)] * rnd.randint(0, 3)
    e = rnd.choice([1, 3]); Y = [Blank()] if e == 1 else [0, 1] * (e - 1) + [Blank()]
    g0 = list(gs); hist = []; first11 = False
    try:
        for k in range(int(sys.argv[3])):
            r = core(gs); hist.append((r[0], list(gs) if len(gs) < 12 else '...'))
            if r[0] == 'ok': gs, Y, st = end_transition(r[1], Y)
            elif r[0] == 'overflow':
                _, pre, g = r; gs, Y, st = overflow(pre, g, Y)
            elif r[0] == 'Eend':
                _, P, rr = r
                reading = gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
                ng, Y, st = local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
            else: break
            yb = ystr(Y).replace('_','')
            if '11' in yb and not first11: first11 = True; print('FIRST 11 at pass', k, 'after', r[0], 'groups', (gs if len(gs)<14 else gs[:14]), 'prev', hist[-2:-1], 'Y', yb[:50]); 
    except Halted as ex:
        halts += 1
        if halts <= 3: print(t, 'HALT start', g0, 'e', e, 'at pass', k, 'last', hist[-3:], 'Y', ystr(Y)[:40])
print('tapes', t + 1, 'halts', halts)
