import sys,pickle,collections; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep, split
from counter import value
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
band=collections.defaultdict(lambda:10**9)
for n in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b)
    t,s=split(it); ds=s[::-1]; X=value(ds); nn=len(ds); c=cut(it)
    # carries still to come into digit q before the run overflows: floor((2^n - 1 - X)/2^q) roughly = number of times digit q is passed
    rem=(1<<nn)-X
    for q,(kk,u,v) in enumerate(ds):
        p=1<<q
        passes=(X%p + rem)//p   # times digit q receives a carry before overflow
        i=len(it)-1-q
        if i>=c:
            d=i-c
            sl=v-passes   # >0 means digit q keeps fuel until overflow (approx)
            key=min(d//10,30)
            band[key]=min(band[key],sl if sl<=0 else (sl).bit_length())
print('min slack (<=0: value, >0: bit length) by depth below cut (10s):',dict(sorted(band.items())))
