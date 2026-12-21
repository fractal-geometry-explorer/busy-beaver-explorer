# Independent check: same trimmed acceleration, but every special sweep is done by the exact RLE oracle
# (direct TM macro simulation), not by the derived rules. Stops (exit 0) when the oracle halts.
import sys,time,pickle,hashlib
sys.path.insert(0,'.')
import longrun
from fastabs import split
from counter import next_special, fast_forward, value
from absrle import oracle, fmtI
from tparse import parse_tokens
from absm import normalize
TB=30; H=2**700; TH=2**TB
def trim(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return it[:i]+[(1,H,H)]
    return it
S=longrun.load(default=None)
if S is None:
    it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
    S={'it':trim(it),'a':a,'b':b,'n':0,'result':None}
last=time.time()
while True:
    it,a,b=S['it'],S['a'],S['b']
    top,seg=split(it); ds=seg[::-1]
    if ds:
        X=value(ds); j,why=next_special(ds,X); K=j-1
        if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    res=oracle(it,a,b)
    if res=='HALT':
        S['result']={'n':S['n'],'state':(it,a,b)}
        longrun.save(S,progress='DONE exact oracle HALT at n=%d'%S['n']); sys.exit(0)
    p=parse_tokens(res)
    if p is None:
        S['result']={'n':S['n'],'unparseable':True,'state':(it,a,b)}
        longrun.save(S,progress='STOPPED unparseable at n=%d'%S['n']); sys.exit(0)
    it,a,b=normalize(*p); it=trim(it)
    if a<H: a=H+a%2
    if b<H: b=H+b%2
    S['it'],S['a'],S['b']=it,a,b; S['n']+=1
    if time.time()-last>240:
        longrun.save(S,progress='n=%d items=%d top=%s'%(S['n'],len(it),fmtI(it[:5],0,0)[:80])); last=time.time()
