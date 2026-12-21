import sys,random
sys.path.insert(0,'/home/user/w')
from steps import run_events, parseR, ttype
from collections import Counter
rnd=random.Random(5); C=Counter(); EX={}
for it in range(20000):
    L=rnd.randint(0,12)
    tl=[rnd.choice((0,1,1,2,2,2,3,4,5,6,7)) for _ in range(L)]
    while tl and tl[-1]==0: tl.pop()
    ev=run_events(tl)
    for x in ev:
        if x[0]!='EV': continue
        _,i,q,pos,R,_=x
        l,bl,_=parseR(R)
        tt=ttype(tl,i-1) if i>0 else '-'
        key=(tt if tt in('w','s','-') else 't%d'%tt,q,min(l,12))
        C[key]+=1; EX.setdefault(key,(tl,bl[:4]))
for k,v in sorted(C.items(),key=str): print(k,v,EX[k])
