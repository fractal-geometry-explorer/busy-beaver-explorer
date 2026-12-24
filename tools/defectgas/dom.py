# dom: read episode lines (block strings) as lists of domains.  C<n> = comb (132z)^n, S<n> = stretch (3)^n, L<n> = lattice
# (1321332z)^n, other blocks literally.   usage: python3 dom.py FILE [maxitems]
import sys,re
def parse(b):
    out=[];i=0;n=len(b)
    pats=[('L','1321332z'),('C','132z'),('S','3')]
    lit=''
    while i<n:
        best=None
        for nm,w in pats:
            k=0
            while b.startswith(w,i+k*len(w)):k+=1
            if (nm=='S' and k>=5) or (nm!='S' and k>=3):
                if best is None or k*len(w)>best[1]*len(best[2]): best=(nm,k,w)
        if best:
            if lit: out.append(lit);lit=''
            out.append('%s%d'%(best[0],best[1])); i+=best[1]*len(best[2])
        else: lit+=b[i];i+=1
    if lit: out.append(lit)
    return out
if __name__=='__main__':
    mx=int(sys.argv[2]) if len(sys.argv)>2 else 14
    for l in open(sys.argv[1]):
        h,_,b=l.partition(' | ')
        if not b: continue
        a=h.split(); print(a[0],a[1],' '.join(parse(b.strip())[:mx]))
