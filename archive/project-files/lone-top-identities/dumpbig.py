# like dump.py but keeps only events at counter length >= NMIN (default 60), to reach many more rounds
import sys, pickle; sys.path.insert(0,'.')
from ev import *
K=int(sys.argv[1]); out=sys.argv[2]; NMIN=int(sys.argv[3]) if len(sys.argv)>3 else 60
W=W1(); L=[]
for k in range(1,K+1):
    lg=derive_log(W)
    L.append([e for e in lg if e[0] not in ('inc',) and (e[1] is None or e[1][0]>=NMIN) and (e[0]!='gap')])
    W,_=predict(W)
    if k%1000==0:
        pickle.dump(L,open(out,'wb')); print(k,flush=True)
pickle.dump(L,open(out,'wb')); print('done')
