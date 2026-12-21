import sys; sys.path.insert(0,'.')
from ev import *
from itertools import groupby
K=int(sys.argv[1])
Ws=rounds(K)
for k in range(1,K+1):
    lg=derive_log(Ws[k-1])
    seq=[]
    for kind,b,a,info in lg:
        if kind=='over': seq.append('o%d'%b[0])
        elif kind=='tail': seq.append('T')
        elif kind=='odd': seq.append('x')
        elif kind=='END': seq.append('E%d'%a[0])
    s=' '.join('%s^%d'%(g,len(list(it))) if True else g for g,it in groupby(seq))
    print(k, s)
