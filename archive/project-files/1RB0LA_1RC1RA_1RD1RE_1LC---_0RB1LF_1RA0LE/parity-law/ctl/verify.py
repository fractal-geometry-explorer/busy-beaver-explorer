import sys; sys.path.insert(0,'/home/user/bbe/tools/py')
from bbtools import ctl
from explore import *
R={(0,0):0,(0,1):1,(1,1):2,(1,0):3,(2,0):3,(3,0):4,(3,1):1,(4,0):5,(4,1):1,(5,0):4}
L={(0,0):0,(0,1):1,(1,1):2,(2,1):1,(2,0):3,(3,1):1}
AL,stl=windowed(L,0);AR,str_=windowed(R,2)
S,h=explore(AL,AR)
Sl=list(S)
print("states",len(AL.states),len(AR.states),"S",len(Sl),"halts",len(h))
print("repo check:",ctl.check(M,AL,AR,Sl), "halting:",ctl.halting(M,AR,Sl))
# coverage test against real run: compute inward state of each side
def inward_state(A_inward_map, cells_far_to_near):
    q=0
    for x in cells_far_to_near:
        q=A_inward_map.get((q,x))
        if q is None: return None
    return q
# rebuild inward maps from edges
def inmap(A):
    return {(p,x):q for (q,x,p) in A.edges}
iL,iR=inmap(AL),inmap(AR)
Sset=set(Sl)
t={};hd=0;s=0;bad=0
import itertools
for k in range(200000):
    lo=min(list(t)+[hd]); hi=max(list(t)+[hd])
    left=[t.get(i,0) for i in range(lo,hd)]          # far to near
    right=[t.get(i,0) for i in range(hi,hd-1,-1)]    # far to near (incl head)
    ql=inward_state(iL,left); qr=inward_state(iR,right)
    if ql is None or qr is None or (s,ql,qr) not in Sset:
        bad+=1
        if bad<5: print("not covered at",k,s,ql,qr)
    r=t.get(hd,0); d=delta[(s,r)]
    if d is None: print("halt"); break
    w,dr,s2=d; t[hd]=w; hd+= 1 if dr=='R' else -1; s=s2
print("uncovered",bad)
from bbtools.machine import Machine
m=Machine.parse(M)
print(m.table[0], m.table[3])
Sset=set(Sl)
print(any(s == 0 and ql in AL.acc and qr in AR.acc for (s, ql, qr) in Sl))
for (s, ql, qr) in Sl:
    for x, qr2 in AR.pops(qr):
        t = m.table[s][x]
        if t is None: continue
        w, d, s2 = t
        if d == 1:
            if not any((s2, p, qr2) in Sset for p in AL.preds(ql, w)): print("R fail",s,ql,qr,x)
        else:
            for y, ql2 in AL.pops(ql):
                if not any((s2, ql2, p0) in Sset for p1 in AR.preds(qr2, w) for p0 in AR.preds(p1, y)):
                    print("L fail",s,ql,qr,x,y,ql2, AR.preds(qr2,w))
