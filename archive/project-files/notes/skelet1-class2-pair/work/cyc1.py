import sys,pickle; sys.path.insert(0,'.')
from fastabs import split
from counter import value, next_special, fast_forward
from absm import step
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); T=12884901886
def find(it):
    for i,x in enumerate(it):
        if isinstance(x,tuple) and len(x)==3:
            for s in (1,2):
                if abs(x[s]-T)<2**20: return i,s,x
for n in range(8):
    top,seg=split(it); ds=seg[::-1]; X=value(ds); j,why=next_special(ds,X); K=j-1
    i,s,x=find(it); q=len(it)-1-i  # ds index
    p=1<<q; c=(X+K)//p-X//p; up=(X+K+p)//(2*p)-(X+p)//(2*p)
    print('n',n,'item',i,'slot',s,x,'q',q,'K',K.bit_length() if K>0 else K,'bits',K>0 and bin(K)[-3:],'c',c,'up',up)
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    i,s,x=find(it); print('   after ff: item',i,'slot',s,x)
    it,a,b,r=step(it,a,b); i,s,x=find(it); print('   after',r,': item',i,'slot',s,x)
