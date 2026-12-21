"""Fit tau_{j,c}(v) (cleanup map of a size-j letter whose right side has capacity k = c mod 2^(j-1)) to the form
out = (form, P*floor((v+a)/b) + q) for v-form inputs v=1..40 and A-form inputs (values 4,8,..)."""
import sys
from trans import trans
def tau(j,c,form,v):
    r=trans(j,0,c+(1<<(j-1))*2,form,v)    # k = c + 2m (avoid k<j edge effects)
    return r[1] if isinstance(r[0],int) else ('ERR',str(r))
def fit(pts):
    forms={o[0] for _,o in pts}
    if len(forms)!=1: return None
    for b in (1,2,4,8,16,32,64,128):
        for a in range(0,b):
            for P in (1,2,4,8,16,32,64,128):
                q={o[1]-P*((v+a)//b) for v,o in pts}
                if len(q)==1: return (forms.pop(),P,a,b,q.pop())
    return 'nofit'
if __name__=="__main__":
 for j in range(1,int(sys.argv[1])+1):
     m=1<<(j-1)
     for c in range(m):
         pv=[(v,tau(j,c,'v',v)) for v in range(1,41)]
         pa=[(v,tau(j,c,'A',v)) for v in range(4,44,4)]
         fv=fit(pv); fa=fit(pa)
         def s(f): return f if not isinstance(f,tuple) else f"{f[0]}: {f[1]}*floor((v+{f[2]})/{f[3]})+{f[4]}"
         print(j,c,'| v-in', s(fv),'| A-in', s(fa))
