import sys,pickle
sys.path.insert(0,'/tmp/inv/cl')
import fix, rel
from fix import TB, DFA, ALL
# right side with exact K
def right_exact(K0,Z0):
    out=[]
    def go(tape,p,s,hi,cs,started):
        steps=0
        while True:
            if p<0:
                if len(cs)+2>rel.LMAX: return
                for g in range(6): go(list(tape),0,g,hi,cs+(('L',s),('R',g)),True)
                return
            r=tape[p]
            if started and s==2 and r==0 and p>=hi:
                out.append((cs,(tape,p))); return
            e=TB[s,r]
            if e is None: return
            tape[p]=e[0]; p+=e[1]; s=e[2]; steps+=1; started=True
            if p>hi: hi=p
            if p>=len(tape)-1: tape.append(0)
            if steps>10**6: return
    tape=[1]*K0+[0]*Z0+[0]*16
    go(tape,K0+Z0-1,2,K0+Z0-1,(),False)
    return out
S={(k,z):ALL for k in range(4) for z in range(4)}
res={}
for z in (1,3):
  for K in list(range(0,40)):
    fix.RF[(K,z,'x')]=None
    orig=fix.right_full
    fix.right_full=lambda k,zz,K=K,z=z: right_exact(K,32+z)
    D=fix.pre(S,0,z,kmin=-1)   # k ignored by our right_full override
    fix.right_full=orig
    res[K,z]=D
    allw = (len(D.d)==1 and D.F=={0})
    print(K,z,"states",len(D.d),"ALL words safe" if allw else ("NO word safe" if not D.F else "some words unsafe"),flush=True)
pickle.dump({k:(v.d,v.F,v.i) for k,v in res.items()},open('/tmp/inv/cl/pc.pkl','wb'))
