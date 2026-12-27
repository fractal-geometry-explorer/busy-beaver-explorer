import os
# macro: find and check *macro shift rules* (translated cycles) from a real configuration.
# From the configuration at step T, runs until the same state comes back with the head displaced by D cells and the
# same cells around it; the cells visited in between are the footprint.  The rule
#     footprint before  ->  footprint after   (head moved by D)
# holds on any tape (the head read nothing else).  It can be applied n times in a row over a periodic stretch when
# the part of the footprint that the next application reuses is left as the rule needs it; this is checked.
# usage: python3 macro.py MACHINE T D [maxsteps] [R]
import sys,subprocess
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from coltree import parse
def find(M,T,D,maxsteps=5000,R=600):
    o=subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),'dumpat'),M,str(T),str(R)],capture_output=True,text=True).stdout.split()
    s0='ABCDEF'.index(o[0]);cells=list(o[2]);TT=parse(M)
    t={i-R:(0 if c=='_' else int(c)) for i,c in enumerate(cells)}
    orig=dict(t);p=0;s=s0;lo=hi=0
    for n in range(1,maxsteps+1):
        tr=TT[(s,t[p])]
        if tr is None: return None
        t[p]=tr[0];p+=tr[1];s=tr[2];lo=min(lo,p);hi=max(hi,p)
        if abs(p)>R-50: return None
        if p==D and s==s0:
            a,b=lo,hi  # footprint
            P=[orig[i] for i in range(a,b+1)];Q=[t[i] for i in range(a,b+1)]
            # iterable?  next application needs P shifted by D
            ok=True
            for i in range(a+D,b+D+1) if D>0 else range(a+D,b+D+1):
                need=orig[i-D]
                have=t[i] if a<=i<=b else orig[i]
                if need!=have: ok=False
            return dict(steps=n,a=a,b=b,P=P,Q=Q,iter=ok,state=o[0],pos=int(o[1]),D=D)
    return None
def show(r):
    a=r['a'];P=r['P'];Q=r['Q'];D=r['D']
    def fmt(w,h): return ''.join(('['+r['state']+']' if i+a==h else '')+str(c) for i,c in enumerate(w))+('['+r['state']+']' if h==a+len(w) else '')
    print('head %s at cell %d from the edge; %d steps, head moves %+d, footprint %d cells [%d..%d], repeatable: %s'%(r['state'],r['pos'],r['steps'],D,len(P),a,r['b'],r['iter']))
    print('  ',fmt(P,0));print('->',fmt(Q,D))
if __name__=='__main__':
    M=sys.argv[1];T=int(float(sys.argv[2]));D=int(sys.argv[3]);ms=int(sys.argv[4]) if len(sys.argv)>4 else 5000
    r=find(M,T,D,ms)
    if r: show(r)
    else: print('no return with displacement',D)
