import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep, split
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
for n in range(int(sys.argv[1])):
    t,s=split(it); L=len(s)
    sm=[(L-1-m,x[0],min(x[1],x[2]) if min(x[1],x[2])<2**20 else '2^%d'%min(x[1],x[2]).bit_length(),'u' if x[1]<x[2] else 'v') for m,x in enumerate(s) if m>=30 and min(x[1],x[2])<2**28]
    it,a,b,r,k=fstep(it,a,b)
    if sm or r=='drop': print(n,'len',L,'K 2^%d'%k.bit_length(),r,'small (fromBottom,k,val,which):',sm)
