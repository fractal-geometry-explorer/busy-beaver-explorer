import sys,pickle; sys.path.insert(0,'.')
from fastabs import split
from counter import value, next_special, fast_forward
from absm import step
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); last=None; out=[]
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]; X=value(ds); j,why=next_special(ds,X); K=j-1
    if last and last.startswith('wall'):
        k,u,v=ds[0]; ov=(1<<len(ds))-X
        out.append((n, k, v-2*ov, (v-1)-(2*ov-1), X%4, a-v, b))
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    it,a,b,last=step(it,a,b)
for o in out[:8]: print(o[:5], 'a-v', o[5], 'b', o[6] if o[6]<10**6 else 'big')
import collections; print(collections.Counter(o[2] for o in out).most_common(5))
