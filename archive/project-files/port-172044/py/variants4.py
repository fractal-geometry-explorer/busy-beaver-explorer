# no fold; monotone crossing of 1 or 2 copies (DOUBLE=1) ; progress output
import sys,time,collections
from macrosim import MSim
import leansim
tab=leansim.tab
DOUBLE=int(sys.argv[1]); TL=float(sys.argv[2])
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
unp=collections.Counter(); T0=time.time()
class V(MSim): pass
def step(self):
    f=self.front
    if f and isinstance(f[-1],list):
        w,n=f[-1]
        r=mono(self.dirR,self.st,w)
        if r:
            f.pop(); self.pushRun(self.back,r[0],n); self.steps+=n*r[1]; self.ncross+=1; return
        if DOUBLE and n>=2:
            r=mono(self.dirR,self.st,w+w)
            if r:
                h=n//2
                if n&1: f[-1][1]=1
                else: f.pop()
                self.pushRun(self.back,r[0],h); self.steps+=h*r[1]; self.ndouble+=1; return
        unp[(self.dirR,self.st,w,min(n,5))]+=1
        if time.time()-T0>TL: raise KeyboardInterrupt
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
def run(s):
    t0=time.time(); n=0
    try:
        while True:
            n+=1
            if s.dirR and not s.front and s.st==0:
                s.nvisit+=1
                if not s.try_jump(): s.back=s.canon()
                if s.nvisit%5000==0 or time.time()-t0>TL:
                    print('visits',s.nvisit,'rounds',n,'gen',s.ngen,'cross',s.ncross,'dbl',s.ndouble,'unpack',s.nunpack,'bit',s.nbit,'t %.0f'%(time.time()-t0)); sys.stdout.flush()
                    if time.time()-t0>TL: print(unp.most_common(8)); return False
            if s.macro(): continue
            s.ngen+=1; s.step()
    except leansim.Halt:
        s.rounds=n; return True
s=V(); t=time.time(); h=run(s)
print('HALT' if h else 'stopped', 'steps ok' if s.steps==853177647932005270554892218084645935472995035642746848454477793277027802995098762076895667304703808111420498351739937140047615589683 else 'BAD', 'rounds',getattr(s,'rounds',0),'gen',s.ngen,'cross',s.ncross,'dbl',s.ndouble,'unpack',s.nunpack,'bit',s.nbit,'L',s.nL,'R',s.nR,'%.0f'%(time.time()-t))
print(unp.most_common(8))
