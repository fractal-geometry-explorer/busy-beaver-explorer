"""Follow the nested-overflow excursion starts (exenum_M3_nested.txt): T random tails each, STOP passes, through
every overflow; record halts, the slot at each nested overflow, and the far-4 window at the end. usage: T STOP"""
import sys, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted
from group_pass import fmt
T, STOP = int(sys.argv[1]), int(sys.argv[2])
P = lambda s: [(2, 2)] * int(s[1:]) if s[0] == 'W' else [tuple(map(int, s.split('.')))]
ALPHA = [(2, 3), (2, 5), (2, 6), (3, 3), (3, 5), (3, 6), (4, 3)]
rnd = random.Random(5); HT = []; HY = []; res = collections.Counter(); slots = collections.Counter(); ends = collections.Counter()
for line in open('exenum_M3_nested.txt'):
    if '|' not in line: continue
    a, b = line.strip().split('|'); form = sum((P(x) for x in a.split()), []); pre = sum((P(x) for x in b.split()), [])
    for t in range(T):
        tail = []; w = rnd.randint(1, 4)
        while len(tail) < 3 * STOP:
            tail.append(rnd.choice(ALPHA)); tail += [(2, 2)] * w; w = min(64, w * 2 + rnd.randint(-1, 1))
        gs = list(reversed(form + pre + tail)) + [(1, 4)]; Y = rnd.choice([[Blank()], [0, 1, 0, 1, Blank()]]); Y0 = list(Y); nov = 0
        try:
            for k in range(STOP):
                r = G.core(gs)
                if r[0] == 'ok': gs, Y, st = G.end_transition(r[1], Y)
                elif r[0] == 'overflow':
                    nov += 1
                    if k > 1: slots[fmt(list(reversed(gs))[:2])] += 1
                    _, pre_, g = r; gs, Y, st = G.overflow(pre_, g, Y)
                elif r[0] == 'Eend':
                    _, P_, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P_ + [1, 1, 1]
                    ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
                else: res['stuck'] += 1; break
            else: res['ran %d passes, overflows %d' % (STOP, nov)] += 1; ends[fmt(list(reversed(gs))[:4])] += 1
        except Halted: res['HALT'] += 1; print('HALT', a, '|', b, 'tail', fmt(tail[:12]), flush=True); HT.append(list(reversed(form + pre + tail)) + [(1, 4)]); HY.append(G.ystr(Y0))
print(dict(res)); print('nested overflow slots (leftmost, slot):', dict(slots)); print('far-4 at end:', dict(ends))
open('nest_halts.txt', 'w').write(''.join(' '.join('%d %d' % g for g in h) + '\n' for h in HT))
print('Y at start of halting runs:', HY)
