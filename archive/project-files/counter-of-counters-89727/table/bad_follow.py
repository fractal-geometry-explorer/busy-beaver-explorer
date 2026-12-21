import sys
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted
def follow(y, K=3000):
    gs = []; Y = [int(c) for c in y.rstrip('_')] + [Blank()]
    for k in range(K):
        try:
            r = G.core(gs)
            if r[0] == 'ok': gs, Y, st = G.end_transition(r[1], Y)
            elif r[0] == 'overflow': _, pre, g = r; gs, Y, st = G.overflow(pre, g, Y)
            elif r[0] == 'Eend':
                _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
                ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
            else: return ('stuck', k)
        except Halted: return ('HALT', k)
        except Exception as e: return (type(e).__name__, k)
        if G.ystr(Y) in ('_',) or (G.ystr(Y).endswith('_') and set(G.ystr(Y)[:-1]) <= {'0','1'} and G.ystr(Y)[:-1] == '01' * (len(G.ystr(Y)[:-1]) // 2)):
            return ('normal', k)
    return ('running', K)
for y in sys.argv[1:]: print(y, follow(y))
