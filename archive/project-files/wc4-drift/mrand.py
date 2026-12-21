"""Random standard digit tapes; at each death of x (S1 run 0 getting the carry) sweep to the next standard state and
report how the neighbour invariants changed.  usage: mrand.py N SEED"""
import sys, random
from collections import Counter, defaultdict
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py')
import digits as D
from events_lib import *
SP=D.SPEC
SP.shapes.update({'U': [(2, 3)], 'V': [(3, 1)]})
for a in range(1, 8):
    for b in range(1, 24):
        if (a, b) != (1, 2) and not any(v == [(a, b)] for v in SP.shapes.values()):
            SP.shapes['W%d%d' % (a, b)] = [(a, b)]
SP.order = sorted(SP.shapes.items(), key=lambda kv: -len(kv[1]))
def std(d): return d[0]==('S',0) and all(w in PH for w,_ in d[1:])
def pairs(d): d=d[1:]; return [(K(d[i],d[i+1]),Dl(d[i],d[i+1])) for i in range(len(d)-1)]
def stop(d):
    j=len(d)-1
    while j>=1 and d[j][0]=='S3': j-=1
    return j
random.seed(int(sys.argv[2])); res=defaultdict(Counter); ex={}
for t in range(int(sys.argv[1])):
    n=random.randint(5,9)
    dg=[('S',0)]+[(random.choice(list(PH)),random.randint(30,300)) for _ in range(n)]
    # plant a dying x at position j (2..n-1) with neighbours
    j=random.randint(3,n-1)
    dg[j]=('S1',0)
    for q in range(j+1,len(dg)): dg[q]=('S3',dg[q][1])
    st=(False,dg,random.randint(30,300)*4+3,'E')
    if not std(dg): continue
    y,x,z=dg[j-1],dg[j],dg[j+1]; w=dg[j-2]
    Ky=K(y,x); pre=pairs(dg)
    # sweep to next standard state
    s=st; ok=False
    for i in range(5000):
        r=SP.sweep(s)
        if r[0]!='ok': res[Ky][r[0]]+=1; break
        s=r[1]
        if std(s[1]): ok=True; break
    if not ok: continue
    post=pairs(s[1]); nd=s[1]
    if len(nd)==len(dg)-1:
        # pairs index: pre[k] is pair (dg[k+1],dg[k+2]); w,y = pre[j-3]; y,x = pre[j-2]; x,z = pre[j-1]
        wy0=pre[j-3] if j>=3 else None; yx=pre[j-2]; xz=pre[j-1]
        wy1=post[j-3] if j>=3 else None; yz=post[j-2]
        same_pre=pre[:max(0,j-3)]==post[:max(0,j-3)]; same_suf=pre[j:]==post[j-1:]
        key=('fewer',Ky, wy1[0]-wy0[0] if wy0 and wy0[0] is not None and wy1[0] is not None else None,
             (wy1[1]-wy0[1]) if wy0 else None, (yz[0]-xz[0])%4, yz[1]-yx[1]-xz[1], same_pre, same_suf, i)
    else:
        key=('len%+d'%(len(nd)-len(dg)),Ky,i)
        ex.setdefault(key,(sh(dg),sh(nd)))
    res[Ky][key[:-1]]+=1
for k in sorted(res, key=str):
    for kk,v in res[k].most_common(): print(k,v,kk)
for k,v in ex.items(): print(k,v)
