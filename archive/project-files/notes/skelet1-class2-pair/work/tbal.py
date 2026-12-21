import sys,pickle,collections; sys.path.insert(0,'.')
from fastabs import fstep
TH=2**30; H=2**700
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
def trim(it,a,b):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH:
            it=it[:i]+[(1,H,H)]; break
    return it, (a if a>=H else H+a%2), (b if b>=H else H+b%2)
T=trim(list(it),a,b); C=collections.Counter(); first={}; d=[0,0,0]; OV={"O-M0","O-M1","O-Z","O-top"}; H2=collections.Counter()
for n in range(4468390):
    try: *T,r,k=fstep(*T)
    except Exception as e: print('stop',n,e); break
    T=list(trim(*T)); C[r]+=1; d[0]+= (1 if r.startswith("wall") else (-1 if r in OV else 0)); d[1]=max(d[1],d[0]); d[2]=min(d[2],d[0]); H2[(d[0],r)]+=1 if False else 0
print("walls minus overflows: final",d[0],"max",d[1],"min",d[2])
