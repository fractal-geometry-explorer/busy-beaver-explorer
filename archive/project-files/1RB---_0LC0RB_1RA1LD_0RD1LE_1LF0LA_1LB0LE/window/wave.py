import sys, inspect, textwrap, math; sys.path.insert(0,'.')
import vx
from vx import VX,M1
from epochmap import counter
src=textwrap.dedent(inspect.getsource(VX.V))
head='    while n > 0:\n'; k=src.index(head)+len(head)
hook='        if self.trace is not None and i%4==self.al: self.trace[i]=max(self.trace.get(i,0),n)\n'
src=src[:k]+hook+src[k:]
ns=dict(vars(vx)); exec(src,ns)
class T(VX):
    V=ns['V']; trace=None; al=0
x=VX(M1); x.start()
while x.round_no<4*11: x.round()
for e in range(11,30):
    X=counter(x)
    y=T(M1); y.t=[int(c) for c in X]; y.V(0,2047); y.t=y.t[1:]; L=len(y.t)
    for v in range(9): y.V(0,1)
    y.trace={}; y.V(0,1)
    w=y.trace; ks=sorted(w)
    inside=[(math.log2(w[i]),i) for i in ks if 160<=i<L-4]
    mn=min(inside); 
    # compare to flow model: prefix sum of D minus digits over old tokens
    print(e,'L',L,'new L',len(y.t),'min log2 wave count inside old tape %.1f at %d'%mn,'at old end %.1f'%max(math.log2(w[i]) for i in ks if L-8<=i<L), 'max %.1f'%max(math.log2(w[i]) for i in ks))
    for _ in range(4): x.round()
