"""Upper-place ones in the top stretch of the counter, along the orbit of the closed map from s4 (lean/Wall.lean).

For each state: the digit pairs (lower, upper) of the counter as written (n + 1 digits), without the top two pairs;
the stretch after the last pair 11; from its first pair 00 on, the number of pairs (0, 1).  `nextS_ne_none_of_stretch`
proves the next state exists whenever that number is at least 2.  Prints the last state where it is below 2.

usage: python3 top_stretch.py T          T states (4000: about 2 min)
"""
import sys; sys.path.insert(0,'.')
import map as m
h,n,N=0,287,248661618204893321077690972086333608119587273855594536335183668357963561277107308855295
T=int(sys.argv[1]); worst=(10**9,0); lastbad=-1
for k in range(T):
    L=n+1
    s=bin(N)[:1:-1].ljust(L,'0')
    P=[(s[2*i]=='1', (s[2*i+1]=='1') if 2*i+1<L else False) for i in range((L+1)//2)]
    body=P[:-2]
    # last 11 pair
    last=max([i for i,x in enumerate(body) if x==(True,True)],default=-1)
    seg=body[last+1:]
    z=next((i for i,x in enumerate(seg) if x==(False,False)),None)
    u=0 if z is None else sum(1 for x in seg[z+1:] if x==(False,True))
    if u<2: lastbad=k
    if k>=30 and u<worst[0]: worst=(u,k)
    if k in (0,1,2,5,20,100): print(k,u,len(seg),len(P))
    r=m.step(h,n,N)
    if r is None: print("TOP",k); break
    h,n,N=r[0],r[1],r[2]
print("min (k>=30):",worst,"last k with fewer than 2:",lastbad,"final n",n)
