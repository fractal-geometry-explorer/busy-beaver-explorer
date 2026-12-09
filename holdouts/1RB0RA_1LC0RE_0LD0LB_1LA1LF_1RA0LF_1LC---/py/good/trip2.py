import os
import sys,re
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from rsim import Sim
from collections import Counter,defaultdict
N=float(sys.argv[1])
s=Sim(); s.st=3
hist=Counter(); dr=defaultdict(Counter); trip=0; prevlv=0; toks=[]; r0p=None; minr0=10**18; gaps=[]; lastex=None
while s.steps<N:
    lv=min(len(s.L),3)
    if s.at_left():
        r0=s.runs()[0]
        if trip>0:
            key=re.sub(r'(3A1 2C0 )+','(3A1 2C0)* ',' '.join(toks)); hist[key]+=1; dr[key][r0-r0p]+=1
            if '1D0' in key:
                if lastex is not None: gaps.append(trip-lastex)
                lastex=trip
        trip+=1; toks=[]; r0p=r0
    if lv!=prevlv: toks.append('%d%s%d'%(lv,'ABCDEF'[s.st],s.h))
    prevlv=lv
    if not s.step(): print('HALT'); break
print('trips',trip)
for k,v in hist.most_common(): print(v,k,dict(dr[k]))
print('gaps between r1-exhaustion trips:',gaps)
