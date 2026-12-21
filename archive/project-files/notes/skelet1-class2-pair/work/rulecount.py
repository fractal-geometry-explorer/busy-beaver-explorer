import sys,pickle,collections; sys.path.insert(0,'.')
from fastabs import fstep, split
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
C=collections.Counter(); ov=[]
for n in range(int(sys.argv[1])):
    L0=len(it); it,a,b,r,k=fstep(it,a,b); C[r]+=1
    if r not in ('carry','drop','drop-a'): ov.append((n,r,len(split(it)[0]),cut(it)))
print(C); print(len(ov), ov[:15])
