import sys,pickle,time
from fastabs import fstep_fb
from absrle import fmtI, oracle
from tparse import parse_tokens
it,a,b,n,hist=pickle.load(open(sys.argv[1],'rb')); TB=int(sys.argv[2]); H=2**int(sys.argv[3])
TH=2**TB
def trim(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return it[:i]+[(1,H,H)]
    return it
st=hist[-1]; t0=time.time(); j=0; last=None
while time.time()-t0<float(sys.argv[4]):
    try: x,aa,bb,r,k=fstep_fb(*st)
    except RuntimeError as e:
        print('step',j,e); last=st; break
    x=trim(x)
    if aa<H: aa=H+aa%2
    if bb<H: bb=H+bb%2
    st=(x,aa,bb); j+=1
    if r.startswith('oracle'): print(j,r,fmtI(x[:8],0,0)[:160])
if last:
    s=last
    for q in range(100000):
        res=oracle(*s)
        if res=='HALT': print('EXACT ORACLE HALT after',q,'sweeps from the accelerated pre-halt state'); break
        s=parse_tokens(res)
    else: print('no exact halt in 100000')
    pickle.dump(last,open(sys.argv[1]+'.prehalt','wb'))
