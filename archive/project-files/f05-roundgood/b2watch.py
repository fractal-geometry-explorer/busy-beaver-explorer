import sys, time; sys.path.insert(0,'.')
import fast
from decimal import Decimal
t=time.time()
h,r,s=fast.run(sys.argv[1], int(Decimal(sys.argv[2])))
prev=None
mn=None
for i,(st,pos,l) in enumerate(h.top):
    if i<14: continue
    mn = l[0] if mn is None else min(mn,l[0])
    sg=''.join('+' if l[j+1]-5*l[j]>0 else '-' for j in range(1,min(len(l)-1,6)))
    key=(l[0],sg[:2])
    if key!=prev: print(i,"steps~1e%d"%(len(str(st))-1),"b1",l[0],"b2,b3 digits",len(str(l[1])),len(str(l[2])) if len(l)>2 else None,"signs",sg, flush=True)
    prev=key
print(sys.argv[1],"events",len(h.top),"min b1 after ev14",mn,"halt" if r=="halt" else "nohalt","%.0fs"%(time.time()-t))
