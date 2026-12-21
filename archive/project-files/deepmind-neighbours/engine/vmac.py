import random
from leanparse import load
from planner import *
w,M,S,C,CH=load('/home/user/dm/cryptids/BusyBeaver/BB6/NonHalt/M_1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RFHHH_0LD1RA.lean')
def flat(runs): return [b for wd,n in runs for _ in range(n) for b in wd]
def conc(l,r,q,d):
    # concrete: left list (nearest first), right list (nearest first); head on l[0] if d=='L' else r[0]
    return (list(l),list(r),q,d)
def norm_c(c):
    l,r,q,d=c
    if d=='L': l=l[:] ; r=r[:]; b=l.pop(0) if l else 0; r.insert(0,b)
    return (l,r,q)
def stepc(c):
    l,r,q=c
    b=r[0] if r else 0; r=r[1:]
    if (q,b) not in QI: return None
    q2,wr,mv=QI[(q,b)]
    if mv=='R': return ([wr]+l,r,q2)
    b2=l[0] if l else 0
    return (l[1:],[b2,wr]+r,q2)
def strip(x):
    x=list(x)
    while x and x[-1]==0: x.pop()
    return x
bad=0
for i,m in M.items():
    q1,d1,lin,rin,q2,d2,lout,rout=m
    for trial in range(5):
        L=[random.randint(0,1) for _ in range(30)]; R=[random.randint(0,1) for _ in range(30)]
        a=norm_c((list(lin)+L,list(rin)+R,q1,d1))
        b=norm_c((flat(lout)+L,flat(rout)+R,q2,d2))
        tgt=(strip(b[0]),strip(b[1]),b[2]); c=a; ok=False
        for s in range(20000):
            if (strip(c[0]),strip(c[1]),c[2])==tgt: ok=True; break
            c=stepc(c)
            if c is None: break
        if not ok: bad+=1; print('macro',i,'fails'); break
print('bad',bad)
steps={}
for i,m in M.items():
    q1,d1,lin,rin,q2,d2,lout,rout=m
    L=[0]*40; R=[0]*40
    a=norm_c((list(lin)+L,list(rin)+R,q1,d1)); b=norm_c((flat(lout)+L,flat(rout)+R,q2,d2))
    tgt=(strip(b[0]),strip(b[1]),b[2]); c=a
    for s in range(20000):
        if (strip(c[0]),strip(c[1]),c[2])==tgt: steps[i]=s; break
        c=stepc(c)
import json; json.dump(steps,open('macro_steps.json','w'))
print(sorted(steps.items(),key=lambda x:x[1])[:20], max(steps.values()))
print({i:steps[i] for i in (96,111,97,99,103,98,115,4,74,100,104,1,102,106,110,114,116,105)})
