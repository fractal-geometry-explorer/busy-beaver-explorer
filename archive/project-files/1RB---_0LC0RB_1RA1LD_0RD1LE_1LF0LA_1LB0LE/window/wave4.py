import sys, inspect, textwrap, math; sys.path.insert(0,'.')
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
def types(X):
    X+='0'*((-len(X))%4); return ''.join({'0110':'d','0010':'d','1100':'D','0000':'z'}[X[i:i+4]] for i in range(0,len(X),4))
E=int(sys.argv[1])
x=VX(M1); x.start()
while x.round_no<4*E: x.round()
X=counter(x)
y=T(M1); y.t=[int(c) for c in X]; y.V(0,2047); y.t=y.t[1:]
for v in range(9): y.V(0,1)
pre=''.join(map(str,y.t)); y.trace={}; y.V(0,1); post=''.join(map(str,y.t))
for _ in range(4): x.round()
tn=types(counter(x))
B=0; rows=[]
for j,t in enumerate(tn):
    n=y.trace.get(4*j,0)
    rows.append((j,t,B,n, (math.log2(n)-(B+17)) if n else None))
    B+= 1 if t=='D' else -1
step=int(sys.argv[2])
for r in rows[::step]: print(r[0],r[1],r[2], r[3] if r[3]<10**6 else '2^%.2f'%math.log2(r[3]), '%.3f'%r[4] if r[4] is not None else None)
print('min dev', min(r[4] for r in rows if r[4] is not None), 'max dev', max(r[4] for r in rows if r[4] is not None))
d=[r[4] for r in rows if r[4] is not None]; print('dev at end', d[-10:])
import collections
pre9=None

m={'0110':'a','0010':'b','1100':'D','0000':'z'}
st=collections.defaultdict(collections.Counter)
pre='0'+pre  # old token j at pre[4j:4j+4]
for j in range(10,len(tn)-30):
    n=y.trace.get(4*j,0)
    o1=m.get(pre[4*j:4*j+4],'?'); o2=m.get(pre[4*j+4:4*j+8],'?')
    nw=m.get(post[4*j:4*j+4],'?')
    st[(o1,o2)][nw]+=1
for k,v in sorted(st.items()): print(k,dict(v))
