import sys, re
sys.path.insert(0,'.')
import vxrec as vx
from sample import parse
R=int(sys.argv[1])
x=vx.VX(vx.M1); x.start()
seen=set(); out=[]
def rec(i,k=0):
    w=''.join(map(str,x.t[i:])).rstrip('0')
    if w in seen: return
    seen.add(w)
    if x.round_no>=R-4: out.append((x.round_no,k,''.join(t if len(t)==1 else '['+t[1:]+']' for t in parse(w))))
vx.REC=lambda self,i,k=0: rec(i,k)
while x.round_no<R: x.round(); rec(0)
def rl(s): return re.sub(r'(D|o|i)\1{3,}', lambda m: m.group(1)+'^%d'%len(m.group(0)), s)
for r,k,s in out: print(r,k,rl(s)[:150])
