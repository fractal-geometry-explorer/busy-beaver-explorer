# dump compressed event logs of rounds 1..K (events other than inc/gap), plus W lengths
import sys, pickle; sys.path.insert(0,'.')
from ev import *
K=int(sys.argv[1]); out=sys.argv[2]
W=W1(); L=[]
for k in range(1,K+1):
    lg=derive_log(W)
    L.append([e for e in lg if e[0] not in ('inc',)])
    W,_=predict(W)
    if k%50==0:
        pickle.dump(L,open(out,'wb')); print(k,flush=True)
pickle.dump(L,open(out,'wb')); print('done')
