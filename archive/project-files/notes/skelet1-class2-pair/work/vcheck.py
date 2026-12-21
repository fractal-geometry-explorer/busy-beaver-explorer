import random
from fastabs import fstep
from absm import normalize
from inv10 import Rof
from absrle import oracle, fmtI
from tparse import parse_tokens
random.seed(7); shown=0
while shown<3:
    n1=random.randint(1,3)
    C1=[(1,random.randint(2,4),random.randint(2**(n1+1),2**(n1+2)))]+[(random.randint(0,1),random.randint(2,4),random.randint(2**(n1+1),2**(n1+2))) for _ in range(n1-1)]
    R=Rof(C1[::-1]); V=max(1,2*R)
    it=[(1,1,50)]+C1+[(1,1,V)]+[(0,3,9),(0,2,8)]; a,b=8,7
    it,a,b=normalize(it,a,b)
    for s in range(3000):
        try: it,a,b,r,k=fstep(it,a,b)
        except Exception as e:
            if 'O-M1 stop (0, 0, 1' in str(e):
                st=(it,a,b); res=oracle(*st)
                for j in range(4):
                    if res=='HALT': break
                    st=parse_tokens(res); res=oracle(*st)
                print(fmtI(it[:8],a,b)[:150],'->',res if res=='HALT' else 'alive after 4 sweeps'); shown+=1
            break
