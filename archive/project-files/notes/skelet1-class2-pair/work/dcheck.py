# Check the deep invariant D on R, per phase. Phase A = fast_forward after a wall; phase B = after O-M.
import sys,pickle,collections,math; sys.path.insert(0,'.')
from fastabs import split
from counter import value, next_special, fast_forward
from absm import step
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
C=collections.Counter(); minA=None; last=None; parbad=0; ulow=None
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]; X=value(ds); j,why=next_special(ds,X); K=j-1
    ph='A' if last and last.startswith('wall') else ('B' if last in ('O-M0','O-M1','O-Z') else 'other')
    c=cut(it); h=len(it)-1-c   # ds index of c
    if ph=='A':
        ov=(1<<len(ds))-X
        for i,(k,u,v) in enumerate(ds[:h]):
            p=1<<i; ji=p-(X%p)+max(v-1,0)*p
            r=math.log2(ji)-math.log2(ov)
            if minA is None or r<minA[0]: minA=(r,i,h,n)
    if ph=='B':
        for (k,u,v) in ds[:h]:
            if k==0 and v%2==0: parbad+=1
            if ulow is None or u<ulow: ulow=u
    C[(ph,why if not isinstance(why,int) else ('deep' if why<h else 'cut/above'))]+=1
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    it,a,b,last=step(it,a,b)
print(dict(C)); print('phase A: min over digits below c of log2(exhaustion time / overflow time):',minA)
print('phase B: d0 with even v below c:',parbad,' min u:',ulow)
