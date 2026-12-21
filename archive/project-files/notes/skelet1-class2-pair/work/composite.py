import sys,pickle; sys.path.insert(0,'.')
from fastabs import fstep, split
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
# go to just before an O-M0 step: fstep 0 is wall, 1 is O-M0
seq=[]
for n in range(6):
    prev=it; it,a,b,r,k=fstep(it,a,b); seq.append((r,k,prev,it))
for r,k,p,q in seq:
    print(r,'K=',k,'len',len(p),'->',len(q))
    for j in (40,41,42,43,46,50):
        print('   ',j,p[j],'->',q[j], q[j+1] if j+1<len(q) else None, q[j-1])
