import sys, collections; sys.path.insert(0,'.')
import f05_run
m=sys.argv[1]; N=float(sys.argv[2])
h,_,_=f05_run.run(m,N)
seen={}
for i,(s,p,l) in enumerate(h.top):
    k=len(l)
    for j in range(2,k):   # pairs (j-1,j), 0-based, j-1>=1
        d=l[j]-5*l[j-1]
        if d not in seen: seen[d]=(i,j,k)
def bal(x,M):
    r=x%M
    return r if r<=M//2 else r-M
c=collections.Counter()
for d,(i,j,k) in seen.items():
    c[tuple(bal(d,5**e) for e in (2,3,4))]+=1
print(len(seen))
for kk,v in c.most_common(30): print(v,kk)
# smallest |d - nearest multiple of 5^e| relative
for M in (2,3,9,5,25,125,625):
    print(M, len(set(d%M for d in seen)))
print(min(abs(d) for d,(i,j,k) in seen.items() if i>30))
