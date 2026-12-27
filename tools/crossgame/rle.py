"""rle.py FILE WIDTH: prints the tapes written by snap as runs of periodic words."""
import sys
def rle(t,minlen=14,maxp=40):
    out=[];i=0;n=len(t);lit=''
    while i<n:
        best=None
        for p in range(1,maxp+1):
            j=i
            while j+p<n and t[j]==t[j+p]: j+=1
            L=j+p-i
            if j>i and L>=2*p and L>=minlen and (best is None or L>best[0]): best=(L,p)
        if best:
            L,p=best;k=L//p
            if lit: out.append(lit);lit=''
            out.append('(%s)^%d'%(t[i:i+p],k));i+=p*k
        else: lit+=t[i];i+=1
    if lit: out.append(lit)
    return out
if __name__=='__main__':
    for l in open(sys.argv[1]):
        a,b,t=l.split();r=rle(t);print(a,b,len(t),len(r));print(' '.join(r)[:int(sys.argv[2])])
