from collections import Counter
from dm import fast
s=(4,0,11); R=[]
while len(R)<200000:
    s=fast(s)
    if s[1]==0: R.append((s[0],s[2]))
for m in (2,3,4,6,9):
    C=Counter((b%m,c%m) for b,c in R[100:]); print(m,len(C),sorted(C))
    C=Counter(((c-2*b)%m) for b,c in R[100:]); print('  c-2b',sorted(C.items()))
    C=Counter(((b+c)%m) for b,c in R[100:]); print('  S',sorted(C.items()))
