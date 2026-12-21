import sys,pickle,collections; sys.path.insert(0,'.')
from fastabs import fstep
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); T=12884901886
C=collections.Counter(); ex={}
for n in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b)
    pres=any(isinstance(x,tuple) and len(x)==3 and T in x[1:] for x in it[30:45])
    C[(r,pres)]+=1
    if not pres and r not in ex: ex[r]=[x for x in it[33:40]]
print(C); 
for r,v in ex.items(): print(r,v)
