import sys, re
from collections import Counter
sys.path.insert(0,'.')
import vxrec as vx
from zparse import zparse
F='0011100'+'1100'*8+'0110'+'0'+'1'+'0110'*11+'0'
E0,E1=int(sys.argv[1]),int(sys.argv[2])
x=vx.VX(vx.M1); x.start()
ctx={'b':None}; seen=set(); W=Counter(); ex={}
def rec(i,k=0):
    b=ctx['b']
    if b is None: return
    w=''.join(map(str,x.t)).rstrip('0')
    body=w[b:]
    if body in seen: return
    seen.add(body)
    t=zparse(body)[1]
    idx=[j for j,c in enumerate(t) if c not in 'Doi' and j>0]
    if not idx: W['none']+=1; return
    lo,hi=idx[0],idx[-1]
    core=''.join(t[max(1,lo-1):hi+2])+('$' if hi+2>=len(t) else '')
    core=re.sub(r'(D|o|i)\1+', lambda m: m.group(1)+'+', core)
    W[core]+=1; ex.setdefault(core,(x.round_no,len(t)-hi))
vx.REC=lambda self,i,k=0: rec(i,k)
while x.round_no<4*E1:
    if x.round_no%4==0 and x.round_no>=4*E0:
        w=x.word(); m=0
        while w.startswith('00110',5*m): m+=1
        ctx['b']=5*m+89
    if ctx['b'] is not None: ctx['b']+=1
    x.round()
print(len(W))
for k,c in W.most_common(): print(c,k,ex.get(k))
