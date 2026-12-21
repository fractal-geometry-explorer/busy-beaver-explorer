import sys,random
sys.path.insert(0,'.')
from dsim import rulecarry,tmcarry
import frontmap as F, lstep3 as S
ls=F.level_state(F.START); E=ls[3][1:]; tail=ls[4]
picks=[]
random.seed(5)
for k in range(400000):
    if E[0][1]<2 and random.random()<0.05: picks.append((list(E),tail))
    E,tail=rulecarry(E,tail) or tmcarry(E,tail)
print(len(picks),'states')
bad=0
for E,tail in picks[:40]:
    res=set()
    for mode,par in (('N',2),('N',8),('E',-1),('E',3)):
        for y in (300,301,302):
            for A,b in ((40,0),(41,1),(60,2)):
                tm=F.state_of((mode,par,y,[(A,b)]+E,tail))
                for j in range(6):
                    tm=F.tm_next(tm)[0]; g=F.level_state(tm)
                    if g is not None and g[3][0][1]>=10 and j>=0 and g[3][0][0]<=12: break
                res.add(S.lbits(g[3][1:],g[4]))
    if len(res)>1: bad+=1; print('NONDET',E)
print('tested',min(40,len(picks)),'states x 36 front variations; nondeterministic',bad)
