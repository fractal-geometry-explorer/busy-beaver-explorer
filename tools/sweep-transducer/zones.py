import sys, collections
def compress(tok, maxp=16, minr=3):
    out=[]; i=0; n=len(tok)
    while i<n:
        best=None
        for p in range(1,maxp+1):
            if i+2*p>n: break
            r=1
            while i+(r+1)*p<=n and tok[i+r*p:i+(r+1)*p]==tok[i:i+p]: r+=1
            if r>=minr and (best is None or r*p>best[0]*best[1]+p): best=(r,p)  # prefer longer coverage
        if best: r,p=best; out.append((tuple(tok[i:i+p]),r)); i+=r*p
        else: out.append(((tok[i],),1)); i+=1
    # merge consecutive singletons into glue strings
    res=[]
    for w,r in out:
        if r==1 and res and res[-1][1]==1: res[-1]=(res[-1][0]+w,1)
        else: res.append((w,r))
    return res
def word(w,d,k):  # k=1 in, 2 out
    s=''.join(t.split(':')[1][k-1] for t in w)
    return s if d=='R' else s[::-1]
def main(fn, top=8):
    sig=collections.Counter(); ex=collections.defaultdict(list); zinfo={}
    for line in open(fn):
        p=line.split(); d=p[0]; tok=p[4:-1]; end=p[-1]
        z=compress(tok)
        key=[d]
        for w,r in z:
            if r==1: key.append('['+word(w,d,1)+'>'+word(w,d,2)+']')
            else: key.append('('+word(w,d,1)+'>'+word(w,d,2)+')^+')
        key.append('|'+end.split(':')[1])
        k=' '.join(key); sig[k]+=1; ex[k].append([r for w,r in z if r>1])
    tot=sum(sig.values()); print('sweeps sampled',tot,'distinct shapes',len(sig))
    for k,c in sig.most_common(top):
        e=ex[k]; rng=[(min(x[j] for x in e),max(x[j] for x in e)) for j in range(len(e[0]))] if e[0] else []
        print(f'{c:5d}  {k[:260]}   exps {rng[:6]}')
if __name__=='__main__': main(sys.argv[1], int(sys.argv[2]) if len(sys.argv)>2 else 8)
