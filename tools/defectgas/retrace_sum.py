# Sums retrace.cpp output: for each (reflections, excursion short of / past the head's origin), how often the head comes back in the same state.
import sys
from collections import defaultdict
agg=defaultdict(lambda:[0,0])
for l in open(sys.argv[1]):
    a=l.split()
    if a[0]=='HALT': print(l); continue
    same=a[1]==a[3]; refl=int(a[5]); rel=int(a[7]); v=int(a[-1])
    agg[(min(refl,3),rel)][0 if same else 1]+=v
for k in sorted(agg): print(' reflections',k[0],'excursion', 'short of origin' if k[1]<0 else ('to origin' if k[1]==0 else 'past origin'),'same',agg[k][0],'shifted',agg[k][1])
