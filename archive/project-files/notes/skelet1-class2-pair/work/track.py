import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
c=cut(it); q=len(it)-1-c+int(sys.argv[2])   # LSB index of the tracked digit (offset relative to cut, + = higher? no: + = deeper toward MSB)
prev=it[len(it)-1-q]; print('track LSB-index',q,'start',prev)
events=[]; vmin=prev[2]; last_rebuild=0
for n in range(1,int(sys.argv[1])+1):
    it,a,b,r,k=fstep(it,a,b)
    i=len(it)-1-q; x=it[i]
    if x!=prev:
        dv=x[2]-prev[2]; du=x[1]-prev[1]
        kind='plain' if (abs(du)<abs(prev[1])//2 and dv<=0) else 'REBUILD'
        if kind=='REBUILD': events.append((n,r,n-last_rebuild,prev[2].bit_length(),vmin.bit_length())); last_rebuild=n; vmin=x[2]
        else: vmin=min(vmin,x[2])
    prev=x
print('rebuilds (step, rule, steps since last, log2 v before, log2 min v since last):',events[:25]); print('count',len(events), 'cut now at LSB-index', len(it)-1-cut(it))
