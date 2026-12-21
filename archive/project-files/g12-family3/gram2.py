from tr import *
from gram import tokens
from collections import Counter
import re, sys
WALK=re.compile(r'^D0 A0 B0 C0( D0 A1 E1 B1)+( D0 A0 B0 C1)?$')
C=Counter(); nev=0; nsteps=0
for i in range(len(J)):
    j,tp=load(i); B=j['B']
    for e in range(int(sys.argv[1])):
        log=[]; r=run(tp,B,'D',B,1,log=log)
        if r[0]!='EV': print('not EV',i,e,r); break
        nev+=1; nsteps+=len(log)
        for tk in tokens(log):
            if '*' in tk: continue
            tk=tk.strip()
            C['WALK' if WALK.match(tk) else tk]+=1
print('events',nev,'steps',nsteps)
for k,v in C.most_common(): print(v,k[:200])
