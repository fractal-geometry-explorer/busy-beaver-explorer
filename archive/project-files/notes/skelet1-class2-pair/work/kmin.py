import sys,pickle,collections; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import split, step
from counter import next_special, fast_forward, value
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
mn=collections.defaultdict(lambda:10**999); mab=collections.defaultdict(lambda:10**999)
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]
    X=value(ds); j,why=next_special(ds,X); K=j-1
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    it,a2,b2,r=step(it,a,b)
    mn[r]=min(mn[r],K); mab[r]=min(mab[r],a,b); a,b=a2,b2
for r in mn: print(r,'min K 2^%d'%mn[r].bit_length(),'min(a,b) read 2^%d'%mab[r].bit_length())
