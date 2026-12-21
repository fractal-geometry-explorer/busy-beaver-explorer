import sys,time
from macrosim import MSim
import leansim
from leansim import segrun
class V(MSim):
    pass
V.pushBit=lambda s,stk,b: stk.append(b)
def step(self):
    f=self.front
    if f and isinstance(f[-1],list):
        w,n=f[-1]
        r=segrun(self.dirR,self.st,w)
        if r and r[1]==self.st:
            f.pop(); self.pushRun(self.back,r[0],n); self.steps+=n*r[2]; self.ncross+=1; return
        if n==1: f.pop()
        else: f[-1][1]=n-1
        f.extend(reversed(w)); self.nunpack+=1; return
    b=f.pop() if f else 0
    t=leansim.tab[self.st][b]; self.steps+=1; self.nbit+=1
    if t is None: raise leansim.Halt()
    x,mv,q2=t; fwd=(mv==1)==self.dirR; self.st=q2
    if fwd: self.back.append(x)
    else:
        f.append(x); self.front,self.back=self.back,f; self.dirR=not self.dirR
V.step=step
s=V(); t=time.time(); s.run(float(sys.argv[1]))
print('steps ok' if s.steps==853177647932005270554892218084645935472995035642746848454477793277027802995098762076895667304703808111420498351739937140047615589683 else 'BAD', 'rounds',s.rounds,'gen',s.ngen,'cross',s.ncross,'unpack',s.nunpack,'bit',s.nbit,'%.0f'%(time.time()-t))
