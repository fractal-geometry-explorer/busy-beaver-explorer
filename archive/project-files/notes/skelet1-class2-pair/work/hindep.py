import sys,pickle,hashlib,time; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from fastabs import fstep
TB=30; H=2**int(sys.argv[1]); TH=2**TB; CUT=2**600
def trim(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return it[:i]+[(1,H,H)]
    return it
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); it=trim(it)
def proj(it):
    out=[]
    for x in it:
        if isinstance(x,tuple) and len(x)==3: out.append((x[0],x[1] if x[1]<CUT else 'B',x[2] if x[2]<CUT else 'B'))
        elif isinstance(x,tuple): out.append(('Y',x[1] if x[1]<CUT else 'B'))
        else: out.append(x)
    return repr(out)
h=hashlib.sha256(); n=0; log=[]
while n<4468397:
    it,a,b,r,k=fstep(it,a,b); it=trim(it)
    if a<H: a=H+(a%2)
    if b<H: b=H+(b%2)
    n+=1; h.update(proj(it).encode()); h.update(r.encode())
    if n%500000==0: log.append((n,h.hexdigest()[:16])); print(n,h.hexdigest()[:16]); sys.stdout.flush()
print('final',n,h.hexdigest()[:16])
