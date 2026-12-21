import sys, re
from collections import Counter
sys.path.insert(0,'.')
import vxrec as vx
from zparse import zparse
R=int(sys.argv[1]); R0=int(sys.argv[2]) if len(sys.argv)>2 else 0
x=vx.VX(vx.M1); x.start()
seen=set(); st=Counter(); ex={}
def shape(toks):
    j=len(toks)
    while j>0 and toks[j-1] in 'Doi': j-=1
    pre=toks[:j]; s=''.join(pre)+'|B'
    s=re.sub(r'(oZ){2,}','(oZ)+',s)
    s=re.sub(r'([Doi])\1+',r'\1+',s)
    return s
def rec(i,k=0):
    w=''.join(map(str,x.t[i:])).rstrip('0')
    if w in seen: return
    seen.add(w)
    if x.round_no<R0: return
    c,out=zparse(w); s=shape(out); st[s]+=1; ex.setdefault(s,(x.round_no,''.join(out)[:100]))
vx.REC=lambda self,i,k=0: rec(i,k)
while x.round_no<R: x.round(); rec(0)
print(len(st))
for s,c in sorted(st.items(),key=lambda a:-a[1]): print(c,s,'   ',ex[s][0])
