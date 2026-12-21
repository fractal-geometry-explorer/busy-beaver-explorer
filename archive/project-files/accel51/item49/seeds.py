import sys,collections
def seeds(t,maxp=24,minrep=3,cover=0.01):
    i=0;n=len(t);cov=collections.Counter()
    while i<n:
        best=0;bp=0
        for p in range(1,maxp+1):
            j=i+p
            while j<n and t[j]==t[j-p]: j+=1
            if j-i>=minrep*p and j-i>best: best=j-i;bp=p
        if best:
            w=t[i:i+bp]
            # canonical: minimal rotation
            r=min(w[k:]+w[:k] for k in range(bp))
            cov[r]+=best; i+=best
        else: i+=1
    out=[]
    for w,c in cov.most_common():
        if c>=cover*n and len(w)>1: out.append(w)
    return out[:6]
for f in sys.argv[1:]:
    t=open(f).read().split()[0]
    ws=seeds(t)
    allw=[]
    for w in ws:
        for k in range(len(w)):
            r=w[k:]+w[:k]
            if r not in allw: allw.append(r)
    print(f.split('/')[-1].replace('.tape',''), ','.join(allw) if allw else '-')
