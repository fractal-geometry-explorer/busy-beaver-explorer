import sys; sys.path.insert(0,'/tmp/w/mac'); from macro import TW
from collections import defaultdict
t=defaultdict(int); h=0; q=0
for s in range(40):
    lo=min(list(t)+[h]); hi=max(list(t)+[h])
    print(s,'ABCDEF'[q],''.join(str(t[i]) for i in range(lo,h)),'|',''.join(str(t[i]) for i in range(h,hi+1)))
    w,d,q2=TW[(q,t[h])]; t[h]=w; h+=d; q=q2
