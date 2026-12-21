import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
def dec(x): return min(x[1],x[2])
c0=cut(it); start=[dec(x) for x in it[c0-1:c0+8]]; tot=[0]*9; prev=start[:]; prevc=c0
for n in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b); c=cut(it)
    cur=[dec(x) for x in it[c-1:c+8]]
    if c==prevc:
        for i in range(9): tot[i]+=prev[i]-cur[i]
    else: print('cut moved at',n,prevc,'->',c)
    prev=cur; prevc=c
print('cumulative losses (ref = cut-1, then cut..cut+7):',tot)
print('error vs 2^k * L_ref:',[tot[i]-2**i*tot[0] for i in range(9)])
