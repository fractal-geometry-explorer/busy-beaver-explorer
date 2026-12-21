import sys; sys.path.insert(0,'.')
import f05_run
from fractions import Fraction
m=sys.argv[1]; N=float(sys.argv[2])
h,_,_=f05_run.run(m,N)
for i,(s,p,l) in enumerate(h.top):
    k=len(l)
    # tau_i: top events until runout, b_i/(18*5^(i-2)) (1-indexed i>=2)
    taus=[ "%.1f"%(l[i]/(18*5**(i-1))) for i in range(1,k-1)]
    rs=[ (l[i]+ (0))%(18*5**(i-1)) for i in range(1,k-1)]
    print(i,k,"tau:",taus[-8:], "last/12*5^(k-2): %.4f"%(l[-1]/(12*5**(k-2))))
