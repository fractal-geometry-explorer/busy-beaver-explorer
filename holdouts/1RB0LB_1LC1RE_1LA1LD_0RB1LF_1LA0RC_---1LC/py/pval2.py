import sys, threading, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))), math
import pskip as PS
import regaccel as RA
from res import Res
m=sys.argv[1]; k=int(sys.argv[2]); N=int(sys.argv[3]); rcap=int(float(sys.argv[4]))
if 'mirror' in sys.argv[6:]: m=RA.mirror(m)
def go():
    a=PS.Runner(m,k,rcap,4); a.resmode=True; a.maxK=int(sys.argv[5]); a.run(10**6, N)
    A=a.arr
    print('res-run arrivals',A,'jumps',a.jumps,'stop',a.stopreason, flush=True)
    b=PS.Runner(m,k,3*10**8,4); b.maxK=int(sys.argv[5]); b.run(10**6, A)
    print('exact skip-run arrivals',b.arr,'jumps',b.jumps, flush=True)
    ok = a.arr==b.arr and a.s.q==b.s.q and len(a.s.L)==len(b.s.L)
    nres=0
    for (s1,c1),(s2,c2) in zip(a.s.L,b.s.L):
        if s1!=s2: ok=False
        if isinstance(c1,Res):
            nres+=1
            if c2 % c1.M != c1.r or abs(c2.bit_length()-1-c1.lg)>3: ok=False; print('res mismatch', c1, c2.bit_length())
        elif c1!=c2: ok=False
    print('agree',ok,'Res counts',nres)
threading.stack_size(1024*1024*1024); t=threading.Thread(target=go); t.start(); t.join()
