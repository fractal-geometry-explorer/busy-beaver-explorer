import pickle,collections,random,sys
from rounds import trace,tk,view
from gfuzz2 import Inv
def rstarts(ev):
    rs=[];prev=None
    for e in ev:
        if e[0]!='E': continue
        if prev is None or len(e[2])>prev: rs.append(e)
        prev=len(e[2])
    return rs
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
C=collections.Counter(); deep=[]
n=0
while n<N:
    k=random.randint(1,10); ws=''.join(random.choice('m0123') for _ in range(k)); d0=random.choice('0123')
    if not Inv(ws,d0): continue
    n+=1
    ev=trace(tk(ws,d0))
    if ev[-1][0]!='R': C['noR']+=1; print('noR',ws,d0,ev[-1][:2]); continue
    rs=rstarts(ev)
    C[('rounds',len(rs))]+=1
    for j,e in enumerate(rs[1:],1):
        t=e[2]; pos=[len(t)-i for i,x in enumerate(t) if x>=4]
        if pos and max(pos)>4: deep.append((ws,d0,j,view(t),max(pos)))
        C[('r',j,'max4depth',max(pos) if pos else 0)]+=1
for k,v in sorted(C.items(),key=str): print(k,v)
print('deep',len(deep)); print(deep[:10])
