import sys,pickle,collections; sys.path.insert(0,'.')
from fastabs import split
from counter import value, next_special, fast_forward
from absm import step
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); T=12884901886
def find(it):
    for i,x in enumerate(it):
        if isinstance(x,tuple) and len(x)==3:
            for s in (1,2):
                if abs(x[s]-T)<2**20: return i,s,x
C=collections.Counter(); pend=None; bad=[]; L=[]
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]; X=value(ds); j,why=next_special(ds,X); K=j-1
    i,s,x=find(it); q=len(it)-1-i; p=1<<q
    c=(X+K)//p-X//p; up=(X+K+p)//(2*p)-(X+p)//(2*p)
    Y=X+K+1; pw=(Y&(Y-1))==0; m=Y.bit_length()-1
    if s==2: pend=c; mA=m; C[('A',why=='overflow',pw,X<p)]+=1
    elif pend is not None and s==1 and x[1]!=T:
        ok=(up==pend+1); C[('B',ok,m-mA if pw else 'np', (X+K)//p - X//p)]+=1 if False else 0; C[('B',ok)]+=1; L.append((X//p%4, (X%p).bit_length(), q, (X+K)//p - X//p, up, (X+K+1).bit_length(), ((X+K+1)%p)==0)) if len(L)<6 else None
        if not ok and len(bad)<5: bad.append((n,pend,up,why))
        pend=None
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    it,a,b,r=step(it,a,b)
print(C,bad); [print(x) for x in L]
