# spacetime: print tape each time head reaches slow-side turning
import sys;from tm import *
M=sys.argv[1];N=int(sys.argv[2]);side=sys.argv[3]
T=parse(M);tape={};p=0;st=0;lo=hi=0;prevd=0;rows=[]
for n in range(N):
    r=tape.get(p,0);w,d,ns=T[(st,r)];tape[p]=w
    if side=='L' and prevd==-1 and d==1 and p<lo+30: rows.append((n,p,st,dict(tape)))
    if side=='R' and prevd==1 and d==-1 and p>hi-30: rows.append((n,p,st,dict(tape)))
    prevd=d;p+=d;st=ns;lo=min(lo,p);hi=max(hi,p)
W=int(sys.argv[4])
for n,pp,s,t in rows[-int(sys.argv[5]):]:
    if side=='L': a=lo
    else: a=hi-W
    print('%9d %5d '%(n,pp-a)+''.join(str(t.get(a+i,0)) if a+i!=pp else 'ABCDEF'[s] for i in range(W)))
