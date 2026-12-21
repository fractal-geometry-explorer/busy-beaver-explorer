"""Check the merger rules for the neighbour invariants (K, Delta) on random quiet neighbourhoods
[0]S [u] w y [0]S1 z (S3)^m [last], m = 0..3 digits below z, all S3.  usage: mverify.py N SEED"""
import sys, random
from collections import Counter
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
def predict(pre, j, kind):
    """pre: pair list; j: index of pair (y,x) in it.  Returns the predicted pair list, without any birth pair."""
    P=list(pre); yx=P[j]; xz=P[j+1] if j+1<len(P) else None
    wy=P[j-1] if j>=1 else None; zv=P[j+2] if j+2<len(P) else None
    out=P[:max(j-1,0)]
    if kind in (3,2):            # x removed
        if wy: out.append(((wy[0]-1)%4, wy[1]-4))
        if xz: out.append(((xz[0]+(kind==2))%4, yx[1]+xz[1]+(-6 if kind==3 else 2)))
        out+=P[j+2:]
    else:                        # x and z removed, y takes z's run
        rz=(xz[1]-2)//4
        if wy: out.append(((wy[0]+rz-1+(kind==0))%4, wy[1]+xz[1]-6+(4 if kind==0 else 0)))
        if zv: out.append((zv[0], yx[1]+zv[1]+(-10 if kind==0 else -14)))
        out+=P[j+3:]
    return out
random.seed(int(sys.argv[2])); c=Counter(); bad=[]
R=lambda lo,hi: random.randint(lo,hi); PL=list(PH)
for t in range(int(sys.argv[1])):
    top=random.random()<0.25
    head=[('S',0)]+([] if top else [(random.choice(PL[:3]),R(5000,50000))])
    w=(random.choice(PL),R(500,5000)); y=(random.choice(PL),R(20,400))
    m=R(0,3); z=('S3',R(20,400)); below=[('S3',R(40,400)) for _ in range(m)]
    dg=head+[w,y,('S1',0),z]+below; L=R(30,300)*4+3
    kind=K(y,('S1',0)); pre=pairs(dg); j=len(head)-1+1  # pair index of (y,x): digits after S: index of y is len(head)
    j=len(head)  # pairs(d) drops d[0]; y is d[len(head)+1] -> pair index len(head)
    s=(False,dg,L,'E'); ok=False
    for i in range(20000):
        r=SP.sweep(s)
        if r[0]!='ok': c[(kind,'STOP',r[0])]+=1; break
        s=r[1]
        if std(s[1]): ok=True; break
    if not ok: continue
    nd=s[1]; born=(s[2]==1 and nd[-1][0]=='S1'); post=pairs(nd)
    if born: post=post[:-1]
    pr=predict(pre,j,kind)
    nn=max(j-1,0)+2
    good = post[:nn]==pr[:nn]
    if good and post!=pr: c['tail differs (later events below)']+=1
    c[(kind,'top' if top else 'mid', 'birth' if born else '', 'OK' if good else 'BAD')]+=1
    if not good and len(bad)<6: bad.append((kind,sh(dg),L,sh(nd),s[2],pre,post,pr))
for k,v in sorted(c.items(),key=str): print(k,v)
for b in bad: print(*b,sep='\n   '); print()
