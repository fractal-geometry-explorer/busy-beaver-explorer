import sys,pickle,collections; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import split, step
from counter import next_special, fast_forward, value
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
C=collections.Counter(); ex=[]
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]
    X=value(ds); j,why=next_special(ds,X); K=j-1
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    c=cut(it)
    # position of the special: digit index 'why' counted from the LSB end of the run
    pos=len(it)-1-why if why!='overflow' else len(top)-1
    it2,a,b,r=step(it,a,b)
    side='above-cut' if pos<c else 'below-cut'
    C[(r,side)]+=1
    if side=='below-cut' and len(ex)<5: ex.append((n,r,pos,c,len(it)))
    it=it2
print(C); print(ex)
