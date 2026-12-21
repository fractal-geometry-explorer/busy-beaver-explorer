import sys, random, collections
from g import *
def clen(tok): m,s=tok; return 2*m-1+(s if s>=0 else 0)
def split2(U,y):
    U=list(U); i=0; d=0
    if y==1:
        if len(U)>1 and regular(U[0]): i=1
        else: U=[(1,3)]+U; d=-4
    while i+1<len(U) and regular(U[i]) and regular(U[i+1]): i+=2
    d+=sum(clen(t) for t in U[:i])
    return tuple(U[i:]),d
seed=int(sys.argv[1]); T=int(sys.argv[2])
rnd=random.Random(seed)
t=((2,END),); p=0
for it in range(T):
    U=M.G(t)
    if isinstance(U,str): print('!!',U,fmt(t)); break
    t,d=split2(U,rnd.randrange(2)); p+=d
    # particle positions
    pos=p; parts=[]
    for tok in t:
        if not regular(tok) and tok[1]!=END: parts.append((pos,fmt((tok,))))
        pos+=clen(tok)
    end=pos
    if it%1==0 and it>=T-60: print(it,p,end,' '.join(f'{end-x}:{n}' for x,n in parts),'|',fmt(t))
