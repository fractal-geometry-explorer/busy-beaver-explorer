import sys, random
from ev2 import events, comp
from collections import Counter, defaultdict
def strip_common(a,b):
    # remove common suffix of block lists
    i=0
    while i<len(a) and i<len(b) and a[-1-i]==b[-1-i]: i+=1
    return a[:len(a)-i], b[:len(b)-i], i
def absn(x):
    return x if x<6 else 'n'
rnd=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
C=Counter(); EX={}
for it in range(int(sys.argv[1])):
    L=rnd.randint(1,20)
    pre=[rnd.choice((1,2)) for _ in range(L)]
    stop=rnd.choice([[],[0],[3],[4],[5],[6],[7],[8],[9],[10],[11]])
    rest=[rnd.choice((0,1,2,3,4,5,6)) for _ in range(rnd.randint(0,5))]
    tl=pre+stop+rest
    while tl and tl[-1]==0: tl.pop()
    ev=events(tl)
    # token types: wall tokens (index<4) type 'w', index 4 = the single 1, then tail tokens
    def ttype(i):
        if i<4: return 'w'
        if i==4: return 's'
        return str(tl[i-5]) if i-5<len(tl) else '?'
    for a,b in zip(ev,ev[1:]):
        if len(a)!=4: continue
        i,q,lead,bl=a
        if len(b)==4:
            i2,q2,lead2,bl2=b
            x,y,common=strip_common(bl,bl2)
            key=(ttype(i2),i-i2,q,absn(lead),tuple(absn(v) for v in x),'->',q2,absn(lead2),tuple(absn(v) for v in y))
        else:
            key=(ttype(i-1) if i>0 else '-',q,absn(lead),tuple(absn(v) for v in bl[:3]),'->',b)
        C[key]+=1; EX.setdefault(key,tl)
print(len(C))
for k,v in sorted(C.items(),key=lambda kv:-kv[1]): print(v,k)
