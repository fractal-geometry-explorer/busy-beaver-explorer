# R (untrimmed): classify each special sweep by the blocker's position relative to the cut; count M/Y items below the cut.
import sys,pickle,collections; sys.path.insert(0,'.')
from fastabs import split
from counter import value, next_special, fast_forward
from absm import step
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
C=collections.Counter(); MY=collections.Counter(); smallv=collections.Counter()
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]; X=value(ds); j,why=next_special(ds,X); K=j-1
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    c=cut(it)
    i=len(it)-1
    while i>=0 and it[i]!='M' and it[i][0]==1 and it[i][1]>=2 and it[i][2]>=1: i-=1
    it,a,b,r=step(it,a,b)
    pos='above' if i<c else ('at' if i==c else 'below%d'%min((i-c)//50*50,500))
    C[(r,pos)]+=1
    c2=cut(it)
    if c2 is not None:
        for x in it[c2:]:
            if x=='M' or (isinstance(x,tuple) and x[0]=='Y'): MY[x if x=='M' else 'Y']+=1
    if n%2000==0: print(n,dict(C),dict(MY),flush=True)
print('final',dict(C),dict(MY))
