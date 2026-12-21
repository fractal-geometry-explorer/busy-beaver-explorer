"""BFS over left parts: state = the K farthest groups (far-first); body = short all-pass group lists so that the
carry reaches the left part; one macro pass (normal frame, Y blank or 0101_); new state = K farthest groups.
Reports reachable states and any with leftmost 1.4 followed by something other than 2.5 / 2.6."""
import sys, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from group_pass import fmt
from bbtools.symtm import Blank, Halted
K = int(sys.argv[1])
BODIES = [[], [(2, 5)], [(4, 3)], [(2, 2), (2, 5)], [(2, 3), (2, 5)], [(2, 2), (2, 2), (4, 3)], [(2, 1)], [(3, 4)]]
starts = [((1, 4), (2, 6), (4, 3)), ((1, 4), (2, 5), (2, 3), (4, 3), (2, 5)), ((1, 2),), ((1, 3), (4, 1))]
seen = set(); todo = []
for s in starts:
    s = tuple(s[:K]); seen.add(s); todo.append(s)
res = collections.Counter(); bad = []
while todo:
    L = todo.pop()
    for B in BODIES:
        for Yb in ([Blank()], [0, 1, 0, 1, Blank()]):
            gs = list(B) + [(2, 2), (2, 5), (2, 2)] + list(reversed(L))      # nearest first; padding keeps the body out of the far K
            try:
                r = G.core(gs)
                if r[0] == 'ok': ng, Y, st = G.end_transition(r[1], Yb)
                elif r[0] == 'Eend':
                    _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
                    ng0, Y, st = G.local(reading, 4, Yb, ctxleft=len(rr) > 2); ng = ng0 + rr[2:]
                elif r[0] == 'overflow': res['overflow'] += 1; continue
                else: res['stuck'] += 1; continue
            except Halted: res['HALT'] += 1; bad.append(('HALT', L, B)); continue
            except Exception as e: res[type(e).__name__] += 1; continue
            far = tuple(reversed(ng))[:K]
            if not far or far[0][0] != 1: res['no-1x-left'] += 1; continue
            res['ok'] += 1
            if far[0] == (1, 4) and len(far) > 1 and far[1] not in ((2, 5), (2, 6), (2, 2)): bad.append(('SLOT', L, B, far))
            if far not in seen and len(seen) < 20000: seen.add(far); todo.append(far)
print('K', K, 'states', len(seen), dict(res))
print('leftmost-1.4 states:', sorted(fmt(list(s)) for s in seen if s[0] == (1, 4))[:60])
for b in bad[:20]: print(b)
