import random, itertools
from sim3 import run, decode, S, A, M3
from Tg import Tg
def sim(s):
    w = A(s[1]) if s[0]=='A' else S(s[1], s[2])
    r = run(M3, w, 10**7)
    if r[0]=='halt': return ('halt',)
    if r[0]=='timeout': return ('timeout',)
    d = decode(r[1])
    return d
def norm(t):
    if t[0]=='S': return ('S',t[1],tuple(t[2]))
    return t
bad={}
cnt=0
for k in range(0,6):
    for cs in itertools.product(range(0,7), repeat=k):
        if k>=4 and random.random()>0.15: continue
        for a in range(0,9):
            s=('S',a,cs); cnt+=1
            try: e=Tg(s)
            except Exception as ex: e=('err',str(ex))
            g=sim(s)
            if norm(e)!=norm(g) if g and g[0]!='S' else (e[0]!='S' or (e[1],tuple(e[2]))!=(g[1],tuple(g[2]))):
                key=(a if a<4 else 'a>=4', cs[:3])
                bad.setdefault((a, cs[:2] if cs else ()), (s,e,g))
for a in range(0,10):
    s=('A',a); e=Tg(s); g=sim(s)
    if norm(e)!=norm(g): print('A',a,e,g)
print(cnt, len(bad))
for k,v in sorted(bad.items(), key=str)[:80]: print(v)
