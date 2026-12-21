import sys,pickle,collections; sys.path.insert(0,'.')
from fastabs import fstep
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
for n in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b)
    if n in (100,101,1000,1001):
        c=cut(it); L=len(it)
        s=''.join(('E' if (x[0]==0 and x[1]%2==0 and x[2]%2==1) else 'o' if (x[0]==0 and x[1]%2==1 and x[2]%2==0) else 'b' if x[0]==0 else '1') for x in it[c:])
        print(n,r,'cut',c,'len',L,'a parity',a%2); print(s)
