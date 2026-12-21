import sys,pickle,collections; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import split, step
from counter import next_special, fast_forward, value
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
OV={'wall','O-M0','O-M1'}; pend=None; E=collections.Counter(); ex=[]
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]; X=value(ds); j,why=next_special(ds,X); K=j-1
    if pend is not None and K>2**100:
        A=pend; e=A-K; key=('+' if e>0 else '-')+str(abs(e).bit_length()) if e!=0 else '0'
        E[key]+=1
        if len(ex)<6: ex.append((n,A.bit_length(),K.bit_length(),key)); 
        pend=None
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    a0=a
    it,a,b,r=step(it,a,b)
    if r in OV:
        t,s=split(it); pend=s[-1][2]   # v of new LSB digit (= A)
print(sorted(E.items(),key=lambda kv:(kv[0][0],int(kv[0][1:]) if kv[0]!='0' else 0))); print(ex)
