"""for each boundary x|x+1, is the state the head comes back in (after leaving rightwards in state q) a function of q?"""
import sys; sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from chain import table as _t
def table(m):
    T = _t(m); return {(i, r): T[i][r] for i in range(len(T)) for r in (0, 1)}
m=sys.argv[1]; N0=int(float(sys.argv[2])); N=int(float(sys.argv[3]))
T=table(m); tape=bytearray(1<<16); h=1<<15; q=0
for _ in range(N0):
    w,d,q2=T[(q,tape[h])]; tape[h]=w; h+=d; q=q2
lo=min(i for i in range(len(tape)) if tape[i]); hi=max(i for i in range(len(tape)) if tape[i])
pend={}; maps={}; bad={}; cnt={}; badL={}; cntL={}
for _ in range(N):
    w,d,q2=T[(q,tape[h])]; tape[h]=w
    if d==1:
        pend[h]=q2          # crossing h|h+1 rightwards
        x=h
        if ('L',x) in pend:
            qo=pend.pop(('L',x)); mp=maps.setdefault(('L',x),{}); cntL[x]=cntL.get(x,0)+1
            if qo in mp and mp[qo]!=q2: badL[x]=1
            mp[qo]=q2
    else:
        x=h-1
        pend[('L',x)]=q2
        if x in pend:
            qo=pend.pop(x); mp=maps.setdefault(x,{})
            cnt[x]=cnt.get(x,0)+1
            if qo in mp and mp[qo]!=q2: bad[x]=bad.get(x,0)+1
            mp[qo]=q2
    h+=d; q=q2
xs=sorted(cnt)
print('lo',lo-lo,'hi',hi-lo)
print('right side passive at boundary x|x+1:', ''.join(('.' if x not in bad else 'X') for x in range(lo,hi)))
print('left side passive at boundary x|x+1: ', ''.join(('.' if x not in badL else 'X') for x in range(lo,hi)))
