import sys, inspect, textwrap, math; sys.path.insert(0,'.')
import vx
from vx import VX,M1
from epochmap import counter
src=textwrap.dedent(inspect.getsource(VX.V))
head='    while n > 0:\n'; k=src.index(head)+len(head)
hook='        if self.trace is not None and i%4==0: self.trace.setdefault(i,[]).append((n,"".join(map(str,self.t[i-1:i+11]))))\n'
src=src[:k]+hook+src[k:]
ns=dict(vars(vx)); exec(src,ns)
class T(VX):
    V=ns['V']; trace=None
E=int(sys.argv[1])
x=VX(M1); x.start()
while x.round_no<4*E: x.round()
X=counter(x)
y=T(M1); y.t=[int(c) for c in X]; y.V(0,2047); y.t=y.t[1:]; L=len(y.t)
for v in range(9): y.V(0,1)
pre=''.join(map(str,y.t))
y.trace={}; y.V(0,1)
post=''.join(map(str,y.t))
out=[]
for p in sorted(y.trace):
    n,ctx=max(y.trace[p]); k=n.bit_length(); c=(1<<k)-n; c2=n-(1<<(k-1))
    out.append((p,k, c if c<c2 else -c2, ctx, post[p:p+4], len(y.trace[p])))
for o in out[:int(sys.argv[2])]: print(*o)
import collections
m={'0110':'a','0010':'b','1100':'D','0000':'z'}
st=collections.defaultdict(collections.Counter)
for (p,k,c,pr,po,na) in out:
    if 200<p<L-40:
        st[(pr[:1],m.get(pr[1:5],pr[1:5]),m.get(pr[5:9],pr[5:9]))][m.get(po,po)]+=1
for kk,v in sorted(st.items()): print(kk,dict(v))
