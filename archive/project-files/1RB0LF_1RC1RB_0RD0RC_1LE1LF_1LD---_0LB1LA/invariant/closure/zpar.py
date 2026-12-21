import sys,pickle,itertools
sys.path.insert(0,'/tmp/inv/cl')
import fix
from fix import DFA, ALL, minimize, TB
import rel
NONE=DFA([[0,0]],set())
exec(open('pc.py').read().split("S={(k,z)")[0].split("from fix import TB, DFA, ALL")[1])
def lang(K,z,targets):
    S={(k,zz):(ALL if (k,zz) in targets or ('z',zz) in targets else NONE) for k in range(4) for zz in range(4)}
    orig=fix.right_full
    fix.right_full=lambda k,zz2: right_exact(K,32+z)
    D=fix.pre(S,0,z,kmin=-1)
    fix.right_full=orig
    return minimize(D)
def examples(D,n=4,maxlen=12):
    out=[]
    for L in range(1,maxlen):
        for w in itertools.product((0,1),repeat=L):
            if w[0]==0: continue
            q=D.i
            for a in reversed(w): q=D.d[q][a]
            if q in D.F: out.append(''.join(map(str,w)))
            if len(out)>=n: return out
    return out
for z in (1,3):
  for K in range(1,14):
    ev=lang(K,z,{('z',0),('z',2)}); z1=lang(K,z,{('z',1)}); z3=lang(K,z,{('z',3)})
    print(K,z,"->Z'even:",examples(ev),"  ->Z'=1 mod4:",examples(z1,2)," ->Z'=3:",examples(z3,2),flush=True)
