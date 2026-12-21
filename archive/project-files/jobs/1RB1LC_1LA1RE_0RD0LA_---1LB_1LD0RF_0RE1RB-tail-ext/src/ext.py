"""Continue the accelerated run of 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB from an overflow event.
State: the list of events (t z W) since the start event; resume from the last one (tape C>0 (1 0)^z W)."""
import sys, os, time, pickle
sys.setrecursionlimit(10000)
from accel import Acc, Halt, Edges
class Stop(Exception): pass
def load_tape(a, t, z, W):
    a.c = {}; a.h = 0; a.q = 2; a.t = t
    cells = [0] + [1, 0] * z
    for d in W: cells += [1, 1] if d == '1' else [1, 0]
    for i, v in enumerate(cells):
        if v: a.c[i] = 1
    a.lo = 0; a.hi = len(cells)
class A(Edges):
    def record_event(s):
        super().record_event()
        e = s.events[-1]
        if e[1] is None: return
        s.out.append(e)
        s.hook()
def run(start, tmax, out, hook, edges=None):
    a = A(log=print); a.out = out; a.hook = hook
    if edges is not None: a.edges = edges
    load_tape(a, *start)
    try: a.main(tmax=tmax, wait0=False)
    except Halt as h: return ('HALT', h.args[0])
    return ('DONE', a.t)
if __name__ == '__main__':
    # test: python3 ext.py EVFILE IDX N : start from event IDX, compare next N events
    ev = [l.split() for l in open(sys.argv[1])]
    i = int(sys.argv[2]); n = int(sys.argv[3])
    st = (int(ev[i][0]), int(ev[i][1]), ev[i][2])
    out = []
    def hook():
        if len(out) >= n: raise Stop
    try: run(st, 1e300, out, hook)
    except Stop: pass
    bad = sum(1 for k in range(n) if (out[k][0], out[k][1], out[k][2]) != (int(ev[i+1+k][0]), int(ev[i+1+k][1]), ev[i+1+k][2]))
    print('compared', n, 'bad', bad)
