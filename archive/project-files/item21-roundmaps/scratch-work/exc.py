from sim3 import *; from Tg import Tg
import itertools,collections,random
def nxt(s):
    w=A(s[1]) if s[0]=='A' else S(s[1],list(s[2]))
    r=run(M3,w,10**7)
    return decode(r[1]) if isinstance(r[0],int) else ('halt',)
exc=collections.Counter(); ex={}
random.seed(2)
for it in range(40000):
    k=random.randint(1,7); a=random.randint(0,6)
    cs=tuple(random.choice([0,0,1,2,3,4,5,6,8,11]) for _ in range(k))
    s=('S',a,cs); t=Tg(s); d=nxt(s)
    if d!=t:
        key=('a0' if a==0 else 'other', d[0], t[0])
        exc[key]+=1
        if key not in ex or len(str(s))<len(str(ex[key][0])): ex[key]=(s,d,t)
for k,v in exc.items(): print(k,v,ex[k])
