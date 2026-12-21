import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep, split
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
mins=[10**9]*8
for n in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b); c=cut(it); t,s=split(it); top=len(t)
    for d in range(8):
        i=c+d
        if i<len(it):
            x=it[i]; m=i-top
            mins[d]=min(mins[d],x[2].bit_length()-m)
print('min over steps of log2(v) - (depth from run top), for the cut digit and the 7 below it:',mins)
