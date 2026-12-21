import sys,time
from macrosim import MSim
import leansim
v=sys.argv[1]
class V(MSim):
    pass
if 'nofold' in v:
    V.pushBit=lambda s,stk,b: stk.append(b)
s=V(); t=time.time(); s.run()
print(v,'steps ok' if s.steps==853177647932005270554892218084645935472995035642746848454477793277027802995098762076895667304703808111420498351739937140047615589683 else 'BAD', 'rounds',s.rounds,'gen',s.ngen,'cross',s.ncross,'dbl',s.ndouble,'unpack',s.nunpack,'bit',s.nbit,'%.0f'%(time.time()-t))
