# no fold, no double crossing, monotone crossing only (every transition inside the word moves forward)
import sys,time
from macrosim import MSim
import leansim
tab=leansim.tab
cache={}
def mono(dirR,st,w):
    key=(dirR,st,w)
    if key in cache: return cache[key]
    q=st; out=[]; res=None
    for b in w:
        t=tab[q][b]
        if t is None or ((t[1]==1)!=dirR): break
        out.insert(0,t[0]); q=t[2]
    else:
        if q==st: res=(tuple(out),len(w))
    cache[key]=res; return res
class V(MSim): pass
def step(self):
    f=self.front
    if f and isinstance(f[-1],list):
        w,n=f[-1]
        r=mono(self.dirR,self.st,w)
        if r:
            f.pop(); self.pushRun(self.back,r[0],n); self.steps+=n*r[1]; self.ncross+=1; return
        if n==1: f.pop()
        else: f[-1][1]=n-1
        f.extend(reversed(w)); self.nunpack+=1; return
    b=f.pop() if f else 0
    t=tab[self.st][b]; self.steps+=1; self.nbit+=1
    if t is None: raise leansim.Halt()
    x,mv,q2=t; fwd=(mv==1)==self.dirR; self.st=q2
    if fwd: self.back.append(x)
    else:
        f.append(x); self.front,self.back=self.back,f; self.dirR=not self.dirR
V.step=step
s=V(); t=time.time(); s.run()
print('steps ok' if s.steps==853177647932005270554892218084645935472995035642746848454477793277027802995098762076895667304703808111420498351739937140047615589683 else 'BAD', s.steps,'rounds',s.rounds,'gen',s.ngen,'cross',s.ncross,'unpack',s.nunpack,'bit',s.nbit,'L',s.nL,'R',s.nR,'visits',s.nvisit,'jumps',s.njump,'%.0f'%(time.time()-t))
