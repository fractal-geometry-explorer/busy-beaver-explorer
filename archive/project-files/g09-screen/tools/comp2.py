import sys
from comp import show
def compress(s, maxp=400, minrep=3):
    out=[]; i=0; n=len(s); raw=0
    while i<n:
        best=None
        for p in range(1,maxp+1):
            if i+p*minrep>n: break
            # quick check
            if s[i:i+p]!=s[i+p:i+2*p]: continue
            w=s[i:i+p]; k=2
            while s.startswith(w,i+k*p): k+=1
            if k>=minrep and (best is None or k*p>best[0]*best[1]+p): best=(p,k)
        if best:
            p,k=best; out.append((s[i:i+p],k)); i+=p*k
        else:
            out.append((s[i],1)); raw+=1; i+=1
    return out,raw
for line in sys.stdin:
    f=line.split()
    out,raw=compress(f[4])
    reps=sorted([(len(w)*k,len(w),k) for w,k in out if k>1],reverse=True)[:4]
    print(sys.argv[1],f[0],'t='+f[1],'len='+f[3],'raw=%d nrep=%d'%(raw,sum(1 for w,k in out if k>1)),'top(cells,period,count)=',reps, flush=True)
