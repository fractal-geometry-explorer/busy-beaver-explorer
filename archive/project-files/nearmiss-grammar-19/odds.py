"""Heuristic halting odds: each distinct born block size s is treated as a random number near s; it hits the bad set
with probability rho(s) = (number of bad values in [s/3, 3s]) / (3s - s/3).  Sum by decade of s."""
import sys, time, bisect, math
from tgram import Tlog, TL_owner, step, norm, Stuck, ZERO
start=sys.argv[1]; secs=float(sys.argv[2])
T=Tlog(); TL_owner[0]=T
p0,s={'A':(3,39),'C':(7,126),'E':(5,76)}[start]
w=[('O',),('P',p0)]; q,r=1,0; c=0; sizes=set(); t0=time.time()
while time.time()-t0<secs:
    w2,q2,r2,n,name=step(w,q,r); w2=norm(w2)
    if name in ZERO:
        sizes.add(w2[-1][1]); w2,q2,r2,ds=T.jump(w2,0)
    w,q,r=w2,q2,r2
    if not w and q==1: c+=1
sizes|=set(T.births)
badv=[]
for j,e in enumerate(T.ev):
    cb=T.cb[j]
    if e[4]=='z_restart': badv+= [cb+i for i in range(1,5)]
    elif e[4].startswith('spawn_zp'): badv+=[cb+i for i in range(1,8)]
badv.sort(); cmax=T.ca[-1]
tot={}
for x in sizes:
    if x>=cmax//3: continue
    k=bisect.bisect_left(badv,x//3); m=bisect.bisect_right(badv,3*x)
    rho=(m-k)/(3*x-x//3)
    d=len(str(x))//10*10
    tot[d]=tot.get(d,0)+rho
print(start,'cycles',c,'sizes',len(sizes),'T to 1e%d'%(len(str(cmax))-1))
acc=0
for d in sorted(tot): print(f"  sizes with {d}-{d+9} digits: expected hits {tot[d]:.3g}")
print('  total beyond 3 digits:',sum(v for d,v in tot.items() if d>=0)-0)
