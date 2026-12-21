import sys,pickle,collections; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fractions import Fraction as F
from fastabs import split, step
from counter import next_special, fast_forward, value
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
prev=None; worst=collections.defaultdict(lambda:None); cnt=collections.Counter()
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]; X=value(ds); j,why=next_special(ds,X); K=j-1
    if K>2**100:
        c=cut(it); L=len(it); cq=L-1-c
        lu={q:F(ds[q][1]<<q,K) for q in range(len(ds))}; lv={q:F(ds[q][2]<<q,K) for q in range(len(ds))}
        if prev is not None:
            plu,pcq=prev
            for q in range(31,cq+1):
                if q-1 in plu and plu[q-1]>=2:
                    r=lv[q]/(2*plu[q-1]-1)
                    band='cut' if cq-q<6 else 'mid'
                    cnt[band]+=1
                    if worst[band] is None or r<worst[band][0]: worst[band]=(float(r),n,q,float(plu[q-1]),float(lv[q]))
        prev=(lu,cq)
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    it,a,b,r=step(it,a,b)
print('samples',dict(cnt)); print('worst ratio lambda_v(q, next big-K) / (2*lambda_u(q-1, this big-K) - 1), restricted to lambda_u>=2:',dict(worst))
