import sys, inspect, textwrap; sys.path.insert(0,'.')
import vx
from vx import VX,M1
from epochmap import counter
src=textwrap.dedent(inspect.getsource(VX.V))
head='    while n > 0:\n'; k=src.index(head)+len(head)
hook='        if self.trace is not None and i%4==0 and n>self.trace.get(i,0): self.trace[i]=n\n'
src=src[:k]+hook+src[k:]
ns=dict(vars(vx)); exec(src,ns)
class T(VX):
    V=ns['V']; trace=None
x=VX(M1); x.start()
while x.round_no<4*11: x.round()
for e in range(11,int(sys.argv[1])):
    X=counter(x)
    y=T(M1); y.t=[int(c) for c in X]; y.V(0,2047); y.t=y.t[1:]; L=len(y.t)
    for v in range(9): y.V(0,1)
    y.trace={}; y.V(0,1)
    ks=[(y.trace.get(p,0).bit_length(),p) for p in range(0,L,4)]
    # running min from the right (the smallest count at or after p) -> where is the count's "last dip"
    lows=[(k,p) for k,p in ks if p>=200]
    q=[k for k,p in ks]
    # 'record lows' positions: p where k(p) < min over all later positions in tape
    sufmin=[0]*len(q); m=10**9
    for j in range(len(q)-1,-1,-1): m=min(m,q[j]); sufmin[j]=m
    print(e,'tokens',L//4,'min k beyond 200: %d at %d'%min(lows),'k at 1/4,1/2,3/4,end:',[q[len(q)*f//4] for f in (1,2,3)],q[-1],
          'suffix-min at 1/2,3/4:',sufmin[len(q)//2],sufmin[3*len(q)//4])
    for _ in range(4): x.round()
