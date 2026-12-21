"""For each 1.3 left form seen at excursion end, random pass bodies: run the macro until the leftmost group
becomes 1.4 (or halt / maxpass) and record the slot group (the group right after 1.4). usage: onethree.py SEED N MAXP"""
import sys, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted
from group_pass import fmt
rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); MAXP = int(sys.argv[3])
FORMS = {'1.3 6.8 2.3': [(1,3),(6,8),(2,3)], '1.3 5.2 3.5': [(1,3),(5,2),(3,5)],
         '1.3 5.2 2.1 3.2': [(1,3),(5,2),(2,1),(3,2)], '1.3 5.1 6.2 3.2': [(1,3),(5,1),(6,2),(3,2)]}
BODY = [(2, 5), (4, 3), (2, 3), (3, 5), (2, 1), (3, 4)]
res = collections.defaultdict(collections.Counter)
for name, form in FORMS.items():
    for t in range(N):
        far = list(form); w = 1
        for i in range(rnd.randint(0, 8)):
            far.append(rnd.choice(BODY)); far += [(2, 2)] * w; w = max(1, w * 2 + rnd.randint(-1, 1))
        gs = list(reversed(far))
        Y = [Blank()] if rnd.random() < .5 else [0, 1, 0, 1, Blank()]
        out = 'maxpass'
        try:
            for k in range(MAXP):
                r = G.core(gs)
                if r[0] == 'ok': gs, Y, st = G.end_transition(r[1], Y)
                elif r[0] == 'overflow': _, pre, g = r; gs, Y, st = G.overflow(pre, g, Y)
                elif r[0] == 'Eend':
                    _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
                    ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
                else: out = 'stuck'; break
                if gs and gs[-1] != (1, 3):
                    out = fmt(list(reversed(gs))[:3]); break
        except Halted: out = 'HALT'
        except Exception as e: out = type(e).__name__
        res[name][out] += 1
for name in FORMS: print(name, '->', dict(res[name].most_common()))
