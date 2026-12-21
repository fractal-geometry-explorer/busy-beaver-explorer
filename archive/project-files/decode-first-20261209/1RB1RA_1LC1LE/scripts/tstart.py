# print L region cells (lo..W0-1) at every moment head at W0 in state A, for a time window
from tm import *
import sys
N0=int(sys.argv[1]);N=int(sys.argv[2]);W0=int(sys.argv[3])
tape={};h=0;s=0;lo=hi=0
for k in range(1,N+1):
    w,d,ns=T[(s,tape.get(h,0))]
    tape[h]=w;h+=d;s=ns;lo=min(lo,h);hi=max(hi,h)
    if k>=N0 and h==W0 and s==0:
        L=''.join(str(tape.get(i,0)) for i in range(lo,W0))
        print(k,lo,L,tape.get(W0,0))
