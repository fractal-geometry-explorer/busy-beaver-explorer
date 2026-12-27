import sys,re
def expand(line):
    a,b=line.split(':'); cells=''
    for tok in b.split():
        s,n=tok.split('^'); cells+=s*int(n)
    return a,cells
def compress(s,maxp=12,minrep=3):
    out=[];i=0;n=len(s);lit=''
    while i<n:
        best=None
        for p in range(1,maxp+1):
            if i+p*minrep>n: break
            w=s[i:i+p];k=1
            while s.startswith(w,i+k*p): k+=1
            if k>=minrep and (best is None or k*p>best[0]*best[1]): best=(k,p)
        if best:
            k,p=best
            if lit: out.append(lit);lit=''
            out.append(f'({s[i:i+p]})^{k}');i+=k*p
        else: lit+=s[i];i+=1
    if lit: out.append(lit)
    return ' '.join(out)
if __name__=="__main__":
    for l in sys.stdin:
        a,c=expand(l); print(a,compress(c)[:int(sys.argv[1]) if len(sys.argv)>1 else 300])
