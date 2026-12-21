import sys,pickle; sys.path.insert(0,'.')
from fastabs import fstep
it0,a0,b0=pickle.load(open('abs_A_5000.pkl','rb'))
def run(it,a,b,n):
    rs=[]
    for _ in range(n): it,a,b,r,k=fstep(it,a,b); rs.append(r)
    return it,a,b,rs
def diff(x,y):
    d=[]
    for i,(p,q) in enumerate(zip(x,y)):
        if p!=q: d.append((i,tuple(qq-pp for pp,qq in zip(p[1:],q[1:])) if isinstance(p,tuple) and isinstance(q,tuple) and len(p)==3 and len(q)==3 else (p,q)))
    return d
base=run(list(it0),a0,b0,int(sys.argv[1]))
for idx in [int(x) for x in sys.argv[2].split(",")]:
  for comp in (1,2):
    it=list(it0); x=list(it[idx]); x[comp]+=2; it[idx]=tuple(x)  # +2 keeps parity
    res=run(it,a0,b0,int(sys.argv[1]))
    print('perturb item',idx,'comp',comp,'rules',base[3]==res[3],'diff',diff(base[0],res[0])[:6],'a,b',res[1]-base[1],res[2]-base[2])
