import sys, subprocess, time
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from group_pass import cells_of, fmt
from bbtools.symtm import Halted
p = subprocess.Popen(['/tmp/tmrun', G.M, '200000', 'at', 'B', 'R', '1000000000'], stdout=subprocess.PIPE, text=True)
first = None
for line in p.stdout:
    if line[:1].isdigit():
        n = int(line.split()[0]); first = (n, G.frame_from_tmrun_line(cells_of(line))); break
p.kill()
print('first B-right frame at step', first[0], first[1])
e, gs = first[1]; gs, Y = G.cs_from_bright(e, gs)
LAST = ['']; LOG = []
K = int(sys.argv[1]); t0 = time.time(); novf = 0
for k in range(K):
    try:
        r = G.core(gs)
        if r[0] == 'ok': gs, Y, st = G.end_transition(r[1], Y)
        elif r[0] == 'overflow':
            _, pre, g = r
            print('OVF pass', k, 'before', fmt(list(reversed(gs)))[:150], flush=True)
            gs, Y, st = G.overflow(pre, g, Y); novf += 1
            print('    after', fmt(list(reversed(gs)))[:150], 'Y', G.ystr(Y)[:60], flush=True)
        elif r[0] == 'Eend':
            _, P, rr = r
            reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
            ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
        else: print('STUCK', k, r); break
    except Halted as ex:
        print('HALT at pass', k, fmt(list(reversed(gs)))); break
    lead = fmt(list(reversed(gs[-6:]))) if gs else ''
    if lead != LAST[0]: LOG.append((k, lead)); LAST[0] = lead
    if '0000' in G.ystr(Y) or '11' in G.ystr(Y).replace('_', ''):
        print('Y invariant broken at pass', k, G.ystr(Y)[:80])
print('passes', k + 1, 'overflows', novf, 'time %.0f s' % (time.time() - t0), 'groups', len(gs), 'Ylen', len(G.ystr(Y)))

for k, l in LOG: print('LEAD', k, l)
