# random-model hazard along the fitted marker-list map of 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC
import sys, math
N=int(sys.argv[1]) if len(sys.argv)>1 else 10**7
L=[1,1,1]; H=0.0; ev=[]
for it in range(N):
    if len(L)==2:
        k,m=L
        if m>=k+2: L=[2*k+3,m-k-2]; continue
        # resolution: m in [0,k+1]; halting iff m==k ; random-model chance 1/(k+2)
        H+=1/(k+2); ev.append((it,k.bit_length()))
        if m==k: print('HALT',it); break
        if m==k+1: L=[1,2*k+3,1]
        else:
            d=k-m
            L=[d,2*m+3] if d%2 else [1,d-1,2*m+3]
    else:
        k,m,n=L
        assert n%2==1
        if m>=k+2: L=[2*k+3,m-k-2,n]
        elif m<=k: L=[1,2*k+n+4]
        else: L=[1,4*k+n+10]
print('iters',N,'events',len(ev),'hazard so far',H)
for frac in (0.5,0.9,1.0):
    i=int(len(ev)*frac)-1; print('event',i,'at iter',ev[i][0],'k bits',ev[i][1])
# hazard of the last 10% of events
last=ev[int(len(ev)*0.9):]
print('hazard last 10%% of events ~ sum 2^-bits:', sum(2.0**-b for _,b in last))
import collections
print('k bits at resolution, last 30:', [b for _,b in ev[-30:]])
