# twin of the Coq run (nofold leansim + macros L/R + canon at visits): rounds, visits, jumps at checkpoints
import sys,time
from macrosim import MSim
import leansim
class V(MSim): pass
V.pushBit=lambda s,stk,b: stk.append(b)
cps=[int(x) for x in sys.argv[1:]]
s=V(); n=0; t0=time.time()
try:
    while True:
        n+=1
        if s.dirR and not s.front and s.st==0:
            s.nvisit+=1
            if not s.try_jump(): s.back=s.canon()
        if n in cps: print('round',n,'visits',s.nvisit,'jumps',s.njump,'front',len(s.front),'back',len(s.back),'dir',s.dirR); sys.stdout.flush()
        if s.macro(): continue
        s.ngen+=1; s.step()
except leansim.Halt:
    print('HALT at round',n,'visits',s.nvisit,'jumps',s.njump,'steps',s.steps,'t %.0f'%(time.time()-t0))
