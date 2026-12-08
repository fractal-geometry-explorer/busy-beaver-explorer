exec(open('exact.py').read())
import sys, re
from collections import Counter
L=int(sys.argv[2]); C=int(sys.argv[1])
X=enc('[1100] [1100] [1101] 1^%d 0'%L)
out=Counter(); tmax=0; worst=None
Xc=X
for c in range(1,C+1):
    r=sendx(0,Xc); Xc=r[1]   # cumulative carries
    if c%int(sys.argv[3]): continue
    X=Xc; res=None
    for n in range(20000):
        r=sendx(4,X)
        if r[0]!='ok': res=('FAIL',n); break
        X=r[1]
        s=show(X).split()[3:]
        body=[t for t in s[:-1]]
        non=[t for t in body if not t.startswith('1')]
        if not non: res=('zero',n); break
        if non==['2','0'] or non==['2']: 
            # single defect: check it's '2 0' pattern contiguous
            res=('one',n); break
    if res is None: res=('?',' '.join(show(X).split()[3:])[:80])
    out[res[0]]+=1
    if res[0] in('zero','one') and res[1]>tmax: tmax=res[1]; worst=c
    if res[0] not in ('zero','one'): print(c,res)
print(out,'max sends',tmax,'at c=',worst)
