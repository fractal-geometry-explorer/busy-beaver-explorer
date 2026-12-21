import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
cnt=0; prevr=None
for n in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b); c=cut(it); L=len(it)
    for i in range(c,L):
        x=it[i]
        if min(x[1],x[2])<2**28 and L-1-i>50:
            cnt+=1
            if cnt<=12: print(n,r,'K 2^%d'%k.bit_length(),'cut',c,'depth',i-c,'fromBottom',L-1-i,x[0],x[1].bit_length(),x[2] if x[2]<2**28 else '2^%d'%x[2].bit_length(), 'next items:',[(y[0],y[1].bit_length(),y[2].bit_length()) for y in it[i-2:i+3]])
print('count',cnt)
