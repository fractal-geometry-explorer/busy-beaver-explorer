import sys, re, time
from collections import Counter
sys.path.insert(0,'.')
import vxrec as vx
from vxu import VXU
from wparse import wparse
E0,E1,S=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
x=VXU(vx.M1); x.start()
while x.round_no<4*E0: x.round()
sig=Counter(); ex={}; c={'n':0}
def signature(p):
    s=''.join(p)
    s=re.sub(r'[Doi]+','T',s)
    return s
def hook(i):
    c['n']+=1
    if c['n']%S: return
    w=''.join(map(str,x.t[i:]))
    p=wparse(w)
    k=signature(p) if p else 'NONE:'+w[:40]
    sig[k]+=1; ex.setdefault(k,''.join(p)[:120] if p else w[:80])
x.hook=hook
t0=time.time()
while x.round_no<4*E1:
    x.round()
    p=wparse(x.word()); k='TOP '+signature(p); sig[k]+=1; ex.setdefault(k,''.join(p)[:120])
print('%.0fs'%(time.time()-t0))
for k,v in sig.most_common(): print(v,k,'   ',ex[k])
