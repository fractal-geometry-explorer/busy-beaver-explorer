import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep, split
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
for n in range(int(sys.argv[1])): it,a,b,r,k=fstep(it,a,b)
t,s=split(it); L=len(s)
small=[(m,L-1-m,x[0],x[1].bit_length(),x[2].bit_length()) for m,x in enumerate(s) if min(x[1],x[2])<2**40]
print('run len',L,'digits with min<2^40:',len(small)); print(small[:60])
