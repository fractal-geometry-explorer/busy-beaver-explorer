import sys, inspect, textwrap; sys.path.insert(0,'.')
import vx
from vx import VX,M1
from epochmap import counter
src=textwrap.dedent(inspect.getsource(VX.V))
head='    while n > 0:\n'; k=src.index(head)+len(head)
hook='        if self.trace is not None and i>=self.lo: self.trace.append((i,n,"".join(map(str,self.t[i:i+8]))))\n'
src=src[:k]+hook+src[k:]
ns=dict(vars(vx)); exec(src,ns)
class T(VX):
    V=ns['V']; trace=None; lo=0
x=VX(M1); x.start()
E=int(sys.argv[1]); while_=None
while x.round_no<4*E: x.round()
X=counter(x)
y=T(M1); y.t=[int(c) for c in X]; y.V(0,2047); y.t=y.t[1:]
for v in range(9): y.V(0,1)
y.trace=[]; y.lo=int(sys.argv[2]); y.V(0,1)
for t in y.trace[:int(sys.argv[3])]: print(t)
print(len(y.trace))
z=T(M1); z.t=[int(c) for c in X]; z.V(0,2047); z.t=z.t[1:]
for v in range(9): z.V(0,1)
a=''.join(map(str,z.t)); z.V(0,1); b=''.join(map(str,z.t))
d=[i for i in range(min(len(a),len(b))) if a[i]!=b[i]]
print('changed cells',len(d),d[:10],d[-5:], len(a),len(b))
print(a[140:180]); print(b[140:180])
TOK={'0110','0010','1100','0000'}
def bad(s,o):
    s=s[o:].rstrip('0'); s+='0'*((-len(s))%4)
    return [i+o for i in range(0,len(s),4) if s[i:i+4] not in TOK]
for nm,s in (('a',a),('b',b)):
    for o in range(4): bb=bad(s,o); print(nm,o,len(bb),bb[:8],bb[-3:])
for sh in range(-4,5):
    m=sum(1 for i in range(40,780) if 0<=i+sh<len(b) and b[i+sh]==a[i]); print('shift',sh,m)
print(y.trace[-5:], y.trace[3100:3110])
import collections
print(collections.Counter(i%4 for i,n,w in y.trace))
