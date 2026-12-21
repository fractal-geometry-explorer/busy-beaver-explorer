"""Deaths in a quiet neighbourhood [0]S [A]u [B]w [a]y [0]S1 [rz]S3 [rv]S3 [last]: sweep to the next standard state
and express the new neighbour invariants by the old ones.  usage: mtype2.py N SEED [vphase]"""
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
P=list(PH)
for t in range(int(sys.argv[1])):
    u=(random.choice(P[:3]),R(5000,50000)); w=(random.choice(P),R(500,5000)); y=(random.choice(P),R(20,400)); x=('S1',0)
    z=('S3',R(20,400)); v=('S3',R(20,400))
    dg=[('S',0),u,w,y,x,z,v]; L=R(30,300)*4+3
    pre=pairs(dg); s=(False,dg,L,'E'); ok=False; path=[]
    for i in range(3000):
        r=SP.sweep(s)
        if r[0]!='ok': res[K(y,x)][('STOP',r[0])]+=1; break
        s=r[1]; ex_=[q for q,_ in s[1] if q not in PH and q!='S']+[ 'S' for q,_ in s[1][1:] if q=='S']
        if ex_ and (not path or path[-1]!='/'.join(ex_)): path.append('/'.join(ex_))
        if std(s[1]): ok=True; break
    if not ok: continue
    nd=s[1]; post=pairs(nd); born=(s[2]==1 and nd[-1][0]=='S1')
    uw,wy,yx,xz,zv=pre
    core=nd[:len(nd)-born]
    dl=len(core)-len(dg)
    if post[0]!=uw: key=('u-w changed',)
    elif dl==-1:   # x gone: (w,y'),(y',z'),(z',v')
        key=('x gone', (post[1][0]-wy[0])%4, post[1][1]-wy[1], (post[2][0]-xz[0])%4, post[2][1]-yx[1]-xz[1], post[3]==zv)
    elif dl==-2:   # x and z gone: (w,y'),(y',v')
        key=('x,z gone', (post[1][0]-wy[0])%4, post[1][1]-wy[1], (post[2][0]-zv[0])%4, post[2][1]-yx[1]-xz[1]-zv[1])
    else: key=('len %d'%dl,)
    key=key+('birth' if born else '', ' '.join(path))
    res[K(y,x)][key]+=1
    ex.setdefault((K(y,x),key),(sh(dg)+' [%d]'%L,sh(nd)+' [%d]'%s[2],i))
for k in sorted(res, key=str):
    for kk,v in res[k].most_common(): print('K(y,x)=',k,v,kk)
for k,v in ex.items(): print(k,v)
