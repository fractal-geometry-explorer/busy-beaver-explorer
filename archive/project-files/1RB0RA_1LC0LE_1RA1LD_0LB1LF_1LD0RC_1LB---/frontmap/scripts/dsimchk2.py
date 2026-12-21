import sys,time
sys.path.insert(0,'.')
from dsim import rulecarry,tmcarry
import frontmap as F, lstep3 as S
ls=F.level_state(F.START); E=ls[3][1:]; tail=ls[4]
n=chk=deep=0; t0=time.time()
for k in range(int(sys.argv[1])):
    r=rulecarry(E,tail)
    if r is None or E[0][1]<2:
        t=tmcarry(E,tail)
        if r is not None:
            chk+=1
            if E[1][1]<2 or S.isQ(E,1): deep+=1
            assert S.lbits(*r)==S.lbits(*t),(k,E,tail)
        r=t
    E,tail=r
print('carries',k+1,'nontrivial carries checked',chk,'of them reaching L3 or deeper',deep,round(time.time()-t0))
