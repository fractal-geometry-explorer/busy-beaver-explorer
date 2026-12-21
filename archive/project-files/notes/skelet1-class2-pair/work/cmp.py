import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
def dec(x): return min(x[1],x[2])
prev=None; rows=[]
for n in range(int(sys.argv[1])+1):
    it,a,b,r,k=fstep(it,a,b)
    if n%1000==0:
        c=cut(it); cur=[dec(x) for x in it[c-2:c+3]]
        if prev and len(prev)==len(cur): rows.append([p-q for p,q in zip(prev,cur)])
        prev=cur
for r in rows: print(r, [ (r[i+1]/r[i] if r[i] else None) for i in range(len(r)-1)])
