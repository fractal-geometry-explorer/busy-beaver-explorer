import sys, collections
from inv import *
stats=collections.Counter(); fails=[]
def test(c, maxsteps, maxanom):
    na=0; prev=None
    for i in range(maxsteps):
        W=c[0]
        if len(W)==1 or (len(W)==2 and W[0]==1):
            na+=1
            if na>maxanom: return 'ok'
            if bad(c): stats['bad-reached']+=1; return 'bad'
        j=J(c)
        if j is None: fails.append((prev,c)); return 'FAIL'
        stats[j]+=1
        c2=bstep(c)
        if c2 is None: fails.append(('none',c)); return 'NONE'
        prev=c; c=c2
    return 'maxsteps'
res=collections.Counter()
for B in range(int(sys.argv[1]),int(sys.argv[2])):
    for shape in ('1','x1'):
        W=[2*B+2] if shape=='1' else [1,2*B]
        for k in range(1,B+1):
            for q in range(1<<(k-1)):
                # counter (k,q) -> (a, G)
                bits=[i for i in range(k-1) if q>>i&1]+[k-1]
                a=bits[0]+1; G=[3*(bits[i+1]-bits[i])-1 for i in range(len(bits)-1)]
                c=(W,a,G)
                if bad(c): continue
                r=test(c,10**6,4); res[r]+=1
    print(B,dict(res),len(fails),flush=True)
print(stats)
for f in fails[:5]: print(f)
