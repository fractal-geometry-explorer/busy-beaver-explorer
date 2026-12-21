import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
mu=10**999; nonplain=0; mina=10**999
for n in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b); c=cut(it)
    for x in it[c:]:
        if not(isinstance(x,tuple) and len(x)==3 and x[0] in (0,1)): nonplain+=1
        else: mu=min(mu,x[1])
    mina=min(mina,a,b)
print('min u in low region 2^%d'%mu.bit_length(),'non-digit items in low region',nonplain,'min(a,b) 2^%d'%mina.bit_length())
