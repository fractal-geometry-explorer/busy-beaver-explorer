import random,sys,collections
from auto import events,tk,Inv
from rstat_lib import rstarts
from incf import rpf
SPT={'m':(2,3),'0':(2,2),'1':(3,3),'2':(3,2),'3':(4,3)}
INV={v:k for k,v in SPT.items()}
def asctr(t):
    if len(t)%2: 
        if t[0]!=3: return None
        top='L'; rest=t[1:]
    else:
        top=INV.get((t[0],t[1])); rest=t[2:]
        if top is None: return None
        top='T'+top
    ds=[INV.get((rest[j],rest[j+1])) for j in range(0,len(rest),2)]
    if None in ds: return None
    return top,ds
def totoks(top,ds):
    t=[3] if top=='L' else list(SPT[top[1]])
    for d in ds: t+=list(SPT[d])
    return t
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
C=collections.Counter(); n=0; ex=[]
while n<N:
    k=random.randint(1,12); ws=''.join(random.choice('m0123') for _ in range(k)); d0=random.choice('0123')
    if not Inv(ws,d0): continue
    n+=1
    ev,_=events(tk(ws,d0))
    E=[e for e in ev if e[0] in 'ER']
    rs=[e for e in rstarts([e for e in ev if e[0]=='E'])]+[ev[-1]]
    for a,b in zip(rs,rs[1:]):
        c=asctr(a[2])
        if c is None: C['E not a counter']+=1; ex.append((ws,d0,a[2][-8:])); continue
        top,ds=c
        r=rpf(1000,top,[],ds)
        if r is None: C['rpf None']+=1; continue
        tx,tp,rout=r
        model=totoks(tp,list(reversed(rout)))
        nxt=b[2]; i=0
        while i<min(len(model),len(nxt)) and model[i]==nxt[i]: i+=1
        C[('depth',len(model)-i, 'has3', '3' in ds)]+=1
for k,v in sorted(C.items(),key=str): print(k,v)
print(ex[:8])

def strip(t):
    for k in range(0,3):
        c=asctr(t[:len(t)-k]) if k else asctr(t)
        if c: return k,c
    return None
