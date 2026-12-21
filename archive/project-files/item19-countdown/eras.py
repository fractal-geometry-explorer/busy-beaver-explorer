"""Exact block lists at the start of each era (the far-end arrival where the front is empty) of the lockstep product's
region-memo run. Usage: python3 eras.py SECONDS OUT.pkl"""
import sys, time, threading, pickle
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/py')
import ratrack as R
RA = R.RA
P = '1RB1LE_1RC1RF_1LA---_---0RA_1RD0LB_0LA1RG_---1RE'
sec = float(sys.argv[1]); outp = sys.argv[2]
def toks(L, k=6):
    res = []; acc = 0
    for r in R.runs_of(L, k):
        if isinstance(r, tuple): acc += r[1]
        elif r == k - 1: acc += 1
        else:
            if acc: res.append(('w', acc)); acc = 0
            res.append(r)
    if acc: res.append(('w', acc))
    return res
recs = []
def go():
    s = RA.Sim(P, 6); s.deadline = time.time() + sec
    sys.setrecursionlimit(1000000); n = 0
    try:
        while time.time() < s.deadline:
            if len(s.R) == 1 and s.d == 1:
                s.q, s.d = s.basic(s.L, s.R, 1, s.q, s.d, None)
                t = toks(s.L[1:]); n += 1
                recs.append((n, int(s.steps), t) if len(recs) < 3000 or True else None)
                if len(recs) > 400000: recs.pop(0)
                continue
            s.q = s.E(s.L, s.R, 1, s.q, s.d, None); s.d = 1
    except Exception as e:
        print('EXC', repr(e))
    pickle.dump(recs, open(outp, 'wb'))
    print('arrivals', n, 'digits', RA.ndigits(s.steps))
threading.stack_size(1024*1024*1024); th = threading.Thread(target=go); th.start(); th.join()
