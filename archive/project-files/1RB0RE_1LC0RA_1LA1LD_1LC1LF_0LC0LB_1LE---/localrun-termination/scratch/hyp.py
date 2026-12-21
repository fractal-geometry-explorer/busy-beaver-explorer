import sys, random, itertools
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phig import end2G
from phimap import norm
from collections import Counter
k=30
C=Counter(); ex={}
for L in range(0,7):
  for X in itertools.product(range(0,6),repeat=L):
    X=list(X)
    if X and X[-1]==0: continue
    for j in (0,1,2):
        big=end2G(k,[1]*j+[2]+X)
        sm=end2G(k,X)
        if sm[0]=='ps':
            pred=('ps',sm[1]-4,tuple([2*j+6]+list(sm[2])))
            ok= big[0]=='ps' and norm(big[1],big[2])==norm(pred[1],pred[2])
        else:
            ok= big[0]==sm[0]
        key=(ok, big[0], sm[0])
        C[key]+=1
        if not ok: ex.setdefault((key,X[0] if X else None),(j,X,big,sm))
print(C)
for k_,v in list(ex.items())[:40]: print(k_,v)
