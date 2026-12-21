"""Deaths in a quiet neighbourhood: [0]S [A]w [a]y [0]S1 [rz]S3 [rv]v [last]; v not S3 unless asked.
Sweep to the next standard state; report the change of the neighbour invariants by K(y,x).  usage: mtype.py N SEED"""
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
random.seed(int(sys.argv[2])); res=defaultdict(Counter); ex={}
R=lambda lo,hi: random.randint(lo,hi)
for t in range(int(sys.argv[1])):
    w=(random.choice(list(PH)),R(500,5000)); y=(random.choice(list(PH)),R(20,400)); x=('S1',0)
    z=('S3',R(20,400)); v=('S3',R(20,400))
    dg=[('S',0),w,y,x,z,v]; L=R(30,300)*4+3
    pre=pairs(dg); s=(False,dg,L,'E'); ok=False; path=[]
    for i in range(3000):
        r=SP.sweep(s)
        if r[0]!='ok': res[K(y,x)][('STOP',r[0])]+=1; break
        s=r[1]; ex_=[q for q,_ in s[1] if q not in PH and q!='S']+[ 'S' for q,_ in s[1][1:] if q=='S']
        if ex_ and (not path or path[-1]!='/'.join(ex_)): path.append('/'.join(ex_))
        if std(s[1]): ok=True; break
    if not ok: continue
    nd=s[1]; post=pairs(nd)+[(None,None)]*4
    # pre: (w,y),(y,x),(x,z),(z,v)   post: (w,y'),(y',z'),(z',v') [+ (v', new)]
    wy,yx,xz,zv=pre; 
    key=(len(nd)-len(dg), (post[0][0]-wy[0])%4 if post[0][0] is not None else None, post[0][1]-wy[1], (post[1][0]-xz[0])%4 if post[1][0] is not None else None, post[1][1]-yx[1]-xz[1] if post[1][1] is not None else None,
         post[2]==zv, ' '.join(path), i)
    res[K(y,x)][key[:-1]]+=1
    ex.setdefault((K(y,x),key[:-1]),(sh(dg)+' [%d]'%L,sh(nd)+' [%d]'%s[2],i))
for k in sorted(res, key=str):
    for kk,v in res[k].most_common(): print('K(y,x)=',k,v,kk)
for k,v in ex.items(): print(k,v)
