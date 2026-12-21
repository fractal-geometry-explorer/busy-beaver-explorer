import sys,time,pickle
sys.path.insert(0,'/tmp/inv/cl')
import gfp
gfp.BIGONLY=True
from fix import ALL,DFA,minimize,normalize,intersect,equal
NONE=DFA([[0,0]],set())
tags=[(('B',k),z) for k in (1,2) for z in [('E',1),('E',5),('E',9),('B',1)]]
S={t:ALL for t in tags}
class D(dict):
    def get(self,k,default=None): return dict.get(self,k,NONE)
for it in range(int(sys.argv[1])):
    t0=time.time(); gfp.TGT.clear(); S2={}
    SS=D(S)
    for t in tags:
        # successor must have the on-pattern residue: handled since only on-pattern tags exist in S (others NONE)
        S2[t]=normalize(minimize(intersect(S[t],gfp.pre(SS,t))))
    ch=[t for t in tags if not equal(S[t],S2[t])]
    print(it,"changed",len(ch),{str(t):len(S2[t].d) for t in tags},round(time.time()-t0),flush=True)
    S=S2
    pickle.dump({t:(S[t].d,S[t].F,S[t].i) for t in tags},open(f'/tmp/inv/cl/within_{it}.pkl','wb'))
    if not ch: print("FIXED POINT"); break
pickle.dump({t:(S[t].d,S[t].F,S[t].i) for t in tags},open('/tmp/inv/cl/within_S.pkl','wb'))
