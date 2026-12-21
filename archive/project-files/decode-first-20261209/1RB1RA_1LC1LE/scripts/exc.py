from tm import *
import sys
N0=int(sys.argv[1]);N=int(sys.argv[2]);B=int(sys.argv[3])
tape={};h=0;s=0;lo=hi=0
inside=False;mx=None;exc=[]
for k in range(1,N+1):
    w,d,ns=T[(s,tape.get(h,0))]
    tape[h]=w;h+=d;s=ns
    if k<N0: continue
    if h>=B and not inside: inside=True;mx=h;t0=k;s0=s
    elif inside:
        if h>mx: mx=h
        if h<B:
            inside=False;exc.append((t0,s0,mx,k-t0,"ABCDEF"[s]))
for e in exc: print(*e)
