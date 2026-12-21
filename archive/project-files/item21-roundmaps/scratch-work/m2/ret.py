import sys,re
sys.path.insert(0,'/home/user/work')
from sim3 import parse
from bits import enc
from turns import comp
T=parse("1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA")
bl=list(map(int,sys.argv[1:]))
w=enc(bl); tape=[0]*20+[int(c) for c in w]+[0]*400; h=20;q='E';n=0
hist=[]
while True:
    s=tape[h]; t=T[(q,s)]
    lo=next(i for i,v in enumerate(tape) if v); hi=max(i for i,v in enumerate(tape) if v)
    hist.append((n,q,h,tape[:],lo,hi))
    if t is None: print('HALT');break
    wr,d,q2=t; tape[h]=wr; h+=d; n+=1; q=q2
    if q=='E' and h<lo: break
# find last D@R
idx=max(i for i,(n,q,h,tp,lo,hi) in enumerate(hist) if q=='D' and h>hi)
for (n,q,h,tp,lo,hi) in hist[idx::int(sys.argv[0:1] and 1)]:
    print(n, comp(''.join(map(str,tp[lo:h])))+' '+q+'> '+comp(''.join(map(str,tp[h:hi+1]))))
