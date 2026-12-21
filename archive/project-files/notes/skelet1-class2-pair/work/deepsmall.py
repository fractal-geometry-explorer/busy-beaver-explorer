# R: below the cut, after every event: count items in "dangerous" forms and parity classes.
import sys,pickle,collections; sys.path.insert(0,'.')
from fastabs import fstep
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
C=collections.Counter(); mins={}
for n in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b); c=cut(it)
    for x in it[c+1:]:
        if not(isinstance(x,tuple) and len(x)==3): C['nondigit '+str(x)[:6]]+=1; continue
        kk,u,v=x
        C[('k%d'%kk,'u%2','odd' if u%2 else 'even','v%2','odd' if v%2 else 'even')]+=1
        for key,val in (('k%d u'%kk,u),('k%d v'%kk,v)):
            mins[key]=min(mins.get(key,val),val)
        if (kk==1 and u==1) or (kk==0 and u==0) or (kk==0 and v==0) or (kk==1 and v<=1): C['danger %r'%(x,)]+=1
    if n%2000==0: print(n,dict(C),mins,'a,b',a.bit_length(),b.bit_length(),flush=True)
print('final',dict(C),mins)
