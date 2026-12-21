# log exact block lists at every right-end arrival (head at right end, blank to the right)
import sys, os, pickle, threading, time
sys.path.insert(0, '/home/user/bbe/tools/py/bbtools')
sys.path.insert(0, '/home/user/bbe/holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/py')
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
import regaccel as RA
import ratrack as RT
def exact(L, k):
    res=[]; acc=0
    for r in RT.runs_of(L, k):
        if isinstance(r, tuple): acc += r[1]
        elif r == k-1: acc += 1
        else:
            if acc: res.append(('w',acc)); acc=0
            res.append(r)
    if acc: res.append(('w',acc))
    return res
def go(m, k, sec, out, maxarr):
    s = RA.Sim(m, k); t0=time.time(); recs=[]
    sys.setrecursionlimit(1000000)
    try:
        while time.time()-t0 < sec and len(recs) < maxarr:
            if len(s.R)==1 and s.d==1:
                recs.append((int(s.steps), 'ABCDEF'[s.q], exact(s.L[1:], k)))
                s.q, s.d = s.basic(s.L, s.R, 1, s.q, s.d, None); continue
            s.q = s.E(s.L, s.R, 1, s.q, s.d, None); s.d = 1
    except Exception as e: print('EXC', e)
    pickle.dump(recs, open(out,'wb')); print('arrivals', len(recs), 'digits', len(str(s.steps)))
m=sys.argv[1]; k=int(sys.argv[2]); sec=float(sys.argv[3]); out=sys.argv[4]; mx=int(sys.argv[5]) if len(sys.argv)>5 else 10**9
threading.stack_size(1024*1024*1024)
th=threading.Thread(target=go, args=(m,k,sec,out,mx)); th.start(); th.join()
