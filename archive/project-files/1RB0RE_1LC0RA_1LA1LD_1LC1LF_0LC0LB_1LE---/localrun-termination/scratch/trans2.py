import sys, random
from ev2 import events
from collections import Counter, defaultdict
def parse(lead,bl):
    a=0
    while a<len(bl) and bl[a]==1: a+=1
    b=bl[a] if a<len(bl) else None
    rest=bl[a+1:] if a<len(bl) else []
    return lead,a,b,rest
def cls(x,big=6):
    if x is None: return 'end'
    return x if x<big else 'n%d'%(x%3)
rnd=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
C=Counter(); EX={}
for it in range(int(sys.argv[1])):
    L=rnd.randint(1,25)
    pre=[rnd.choice((1,2)) for _ in range(L)]
    stop=rnd.choice([[],[0],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[20],[21],[22]])
    rest=[rnd.choice((0,1,2,3,4,5,6,7,8)) for _ in range(rnd.randint(0,6))]
    tl=pre+stop+rest
    while tl and tl[-1]==0: tl.pop()
    ev=events(tl)
    def ttype(i):
        if i<4: return 'w'
        if i==4: return 's'
        return str(tl[i-5])
    for x,y in zip(ev,ev[1:]):
        if len(x)!=4: continue
        i,q,lead,bl=x
        l,a,b,rest=parse(lead,bl)
        tt=ttype(i-1) if i>0 else '-'
        if len(y)==4:
            i2,q2,lead2,bl2=y
            l2,a2,b2,rest2=parse(lead2,bl2)
            same = rest2==rest
            key=(tt,q,cls(l),'a0' if a==0 else ('a1' if a==1 else 'a+'),cls(b),'->',q2,cls(l2),('da=%d'%(a2-a)) ,('db=%d'%(b2-b) if (b is not None and b2 is not None) else ('b2=%s'%cls(b2))),'REST same' if same else 'REST changed')
        else:
            key=(tt,q,cls(l),'a0' if a==0 else 'a+',cls(b),'->',y[0])
        C[key]+=1; EX.setdefault(key,(tl,x,y))
print(len(C))
for k,v in sorted(C.items(),key=lambda kv:str(kv[0])): print(v,k)
