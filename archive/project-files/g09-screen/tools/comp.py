import sys
def compress(s, maxp=40, minrep=3):
    out=[]; i=0; n=len(s); raw=0
    while i<n:
        best=None
        for p in range(1,maxp+1):
            if i+p*minrep>n: break
            w=s[i:i+p]; k=1
            while s.startswith(w,i+k*p): k+=1
            if k>=minrep and (best is None or k*p>best[0]*best[1]+p): best=(p,k)   # prefer smaller p unless clearly longer
        if best:
            p,k=best; out.append((s[i:i+p],k)); i+=p*k
        else:
            out.append((s[i],1)); raw+=1; i+=1
    return out,raw
def show(out,maxlen=100000):
    r=[]; buf=''
    for w,k in out:
        if k==1: buf+=w
        else:
            if buf: r.append(buf); buf=''
            r.append('(%s)^%d'%(w,k))
    if buf: r.append(buf)
    return ' '.join(r)[:maxlen]
if __name__=='__main__':
    maxlen=int(sys.argv[1]) if len(sys.argv)>1 else 300
    for line in sys.stdin:
        f=line.split()
        if f[0] not in 'LR': print(line.strip()); continue
        out,raw=compress(f[4])
        nrep=sum(1 for w,k in out if k>1)
        big=max([len(w)*k for w,k in out if k>1] or [0])
        print('%s t=%s st=%s len=%s raw=%d reps=%d bigfrac=%.2f | %s'%(f[0],f[1],f[2],f[3],raw,nrep,big/len(f[4]),show(out,maxlen)))
