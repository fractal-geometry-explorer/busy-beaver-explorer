import sys,pickle,collections; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import split, step
from counter import next_special, fast_forward, value
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
mind=10**9; H=collections.Counter(); topmin=10**9
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]
    X=value(ds); j,why=next_special(ds,X); K=j-1
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    c=cut(it); pos=len(it)-1-why if why!='overflow' else len(top)-1
    it2,a,b,r=step(it,a,b)
    if pos>=c:
        d=pos-c; H[min(d//100,20)]+=1
        if d<mind: mind=d; print(n,r,'drop depth below cut',d,'len',len(it)-c,flush=True)
    # smallest value among the 3 digits just below the cut
    for x in it2[c:c+3]:
        if isinstance(x,tuple) and len(x)==3: topmin=min(topmin,min(x[1],x[2]))
    it=it2
print('min drop depth',mind,'hist(by 100)',sorted(H.items()),'min value in 3 digits under cut 2^%d'%topmin.bit_length())
