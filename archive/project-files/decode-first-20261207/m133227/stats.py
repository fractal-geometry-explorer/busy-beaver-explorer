from dm import fast
from collections import Counter
import sys
s=('D0',0,0,4); C=Counter(); prev=None; Hs=[]; Bs=[]; Ap=[]
N=int(float(sys.argv[1]))
for i in range(N):
    p=s; s=fast(s)
    if s is None: print("HALT from",p); break
    C[(p[0],s[0])]+=1
    if s[0]=='H' and p[0]=='B': Hs.append((i,s))
    if s[0]=='B' and s[2]==0 and s[3]==0: Bs.append((i,s))
    if s[0]=='A_pos' and s[2]==0: Ap.append((i,s))
print(C)
print("H entries",len(Hs),Hs[:20])
print("B(a,0,0,d) count",len(Bs),[x[1][1] for x in Bs][:60])
print("A_pos k=0", len(Ap), Ap[:10])
print(s)
