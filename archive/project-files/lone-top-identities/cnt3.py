import sys, pickle; sys.path.insert(0,'.')
from ev import *
from itertools import groupby
K=int(sys.argv[1])
W=W1(); out=[]
for k in range(1,K+1):
    lg=derive_log(W)
    seq=[]
    for kind,b,a,info in lg:
        if kind=='over': seq.append('o%d'%b[0])
        elif kind=='tail': seq.append('T')
        elif kind=='odd': seq.append('x')
        elif kind=='END': seq.append('E%d'%a[0])
    s=' '.join(('%s^%d'%(g,n) if n>1 else g) for g,n in ((g,len(list(it))) for g,it in groupby(seq)))
    out.append(s)
    if k%2==0: print(k, s, flush=True)
    W,_=predict(W)
pickle.dump(out,open('sig_%d.pkl'%K,'wb'))
