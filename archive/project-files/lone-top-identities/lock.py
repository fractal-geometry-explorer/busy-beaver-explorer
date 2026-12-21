# check the pre-fill lockstep on all passes at level sizes given: entry_(i+1) = 4 entry_i - 3 prev_(i+1)
import sys, os; sys.path.insert(0,'.')
from logs import L
from law import runs
for Np in map(int, sys.argv[1:]):
    X=4**Np; prev=None; tot=ok=0; bad=[]
    for k,lg in enumerate(L,1):
        R=[Js for n,Js in runs(lg) if n==Np]
        if not R: continue
        us=[X-J for J in R[0]]
        if prev is not None:
            pk,pu=prev
            for i in range(1,len(us)):
                if i<len(pu):
                    tot+=1
                    if us[i]==4*us[i-1]-3*pu[i]: ok+=1
                    else: bad.append((k,i+1,len(us),len(pu), round(us[i]/X,4)))
        prev=(k,us)
    print(Np,'lockstep ok',ok,'of',tot,'exceptions (round, entry, len, prevlen, u/X):',bad[:20], '...' if len(bad)>20 else '')
