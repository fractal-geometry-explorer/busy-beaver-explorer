import pickle,sys,collections
from fastabs import fstep
from inv10 import INV
it,a,b=pickle.load(open(sys.argv[1],'rb'))
def seg(it):
    # bottom segment from the lowest top-digit candidate: last index i with item d0(0,v) or W(1,v) such that everything below is plain digits
    j=len(it)
    while j>0 and isinstance(it[j-1],tuple) and len(it[j-1])==3: j-=1
    s=it[j:]
    # find the lowest wall-like digit
    for i in range(len(s)-1,-1,-1):
        k,u,v=s[i]
        if (k==0 and u==0) or (k==1 and u==1): return s[i:],it[:j]+s[:i]
    return None,None
if __name__!="__main__": raise SystemExit
c=collections.Counter()
for n in range(int(sys.argv[2])):
    sg,above=seg(it)
    if sg is None: c['noseg']+=1
    else:
        ok=INV(sg[::-1],a,b); c[ok]+=1
        if not ok and c[False]<4:
            from inv10 import INV as I; print(n,'fail',I(sg[::-1],a,b,True), 'top',sg[:2], 'above last',above[-1:] )
    it,a,b,r,k=fstep(it,a,b)
print(c)
