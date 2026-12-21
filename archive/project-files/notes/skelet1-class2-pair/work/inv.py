import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep, split
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
Ds=[0,3,10,30,100]; worst={D:10**9 for D in Ds}; topw=10**9
for n in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b)
    t,s=split(it); L=len(s)
    for m,x in enumerate(s):
        g=min(x[1],x[2]).bit_length()-m
        fb=L-1-m
        for D in Ds:
            if fb>=D and m>=30 and g<worst[D]: worst[D]=g
print('min over run depth m>=30 of log2(min(u,v))-m, excluding the last D digits:',worst)
