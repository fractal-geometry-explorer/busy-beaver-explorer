import sys,pickle,collections; sys.path.insert(0,'.')
from fastabs import fstep
TH=2**30; H=2**700
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
def trim(it,a,b):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH:
            it=it[:i]+[(1,H,H)]; break
    return it, (a if a>=H else H+a%2), (b if b>=H else H+b%2)
T=trim(list(it),a,b); C=collections.Counter(); first={}; m=[10**9,0]
for n in range(4468390):
    try: *T,r,k=fstep(*T)
    except Exception as e: print('stop',n,e); break
    T=list(trim(*T)); C[r]+=1; c=len(T[0])-1; m[0]=min(m[0],c); m[1]=max(m[1],c)
print("cut index min",m[0],"max",m[1],"final",len(T[0])-1)
