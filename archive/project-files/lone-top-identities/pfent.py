import sys; sys.path.insert(0,'.')
from logs import L
from law import runs
from fractions import Fraction as F
N=int(sys.argv[1]); a,b=int(sys.argv[2]),int(sys.argv[3])
X=4**N
for k in range(a,b+1):
    lg=L[k-1]
    for n,Js in runs(lg):
        if n==N:
            us=[X-J for J in Js]
            print(k,len(us),' '.join('%.6f'%(u/X) for u in us))
