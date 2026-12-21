import sys,os,pickle,collections
ARG=sys.argv[1:]; sys.argv=['x']
from driver2 import *
THRESH=50
def mask(xs): return tuple((w,(n if n<THRESH else -1)) for w,n in xs)
c=pickle.load(open(ARG[0],'rb'))['c']; n=0; seen=collections.defaultdict(list)
while n<int(ARG[1]):
    res,cmds,c=drive2(c,1); n+=len(cmds)
    if res!='MAXCMDS': print('RES',res,n); break
    if cmds and cmds[-1][0]=='b':
        s=(mask(c[0]),mask(c[1]),c[2]); seen[s].append((n,[x for w,x in c[0]+c[1] if x>=THRESH]))
print('nsnaps',sum(len(v) for v in seen.values()),'distinct',len(seen))
for s,L in sorted(seen.items(),key=lambda kv:-len(kv[1]))[:3]:
    ns=[a for a,b in L]; print('occ',len(L),'ns',ns[:12])
    if len(L)>=3:
        (a0,A),(a1,B),(a2,C)=L[-3:]
        bad=[(i,b-a,cc-b) for i,(a,b,cc) in enumerate(zip(A,B,C)) if (b-a)!=(cc-b)]
        print(' nonlinear',len(bad),[(i,d1,d2/d1 if d1 else None) for i,d1,d2 in bad[:6]])
