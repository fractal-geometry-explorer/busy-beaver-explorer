# F248 case: lone d0 = D1, last ws digit D3. Events after rs3 (right = 0^12 1^7 r).
import gen3
from gen3 import *
def valid4(t): return t and t[0]==3 and all(n in (2,3,4) for n in t[1:]) and len(t)>=3
gen3.valid=valid4
if __name__=='__main__':
    import json
    F=json.load(open('/mnt/project-files/translated-counter-higher/frozen_walkers.json'))
    tau=F['F248'][:-1]
    B=[0,0,0,0]+[0]*8+[1]*7
    ev=run(tau,B+[0]*60,len(B))
    n=len(tau)
    for e in ev: print(e[0],e[1],len(e[2])-n,e[2][n-8:],''.join(map(str,e[3])),e[4:])
