# Write a 0/1 tape as runs of periodic words: python3 tools/seas/comp.py < snapat-output
import sys
def comp(t,maxp=16,minrep=3):
    out=[];i=0;n=len(t);lit=''
    while i<n:
        best=None
        for p in range(1,maxp+1):
            k=1
            while i+(k+1)*p<=n and t[i+k*p:i+(k+1)*p]==t[i:i+p]: k+=1
            if k>=minrep and k*p>=12: best=(p,k);break
        if best:
            if lit: out.append(lit);lit=''
            p,k=best; out.append(f'({t[i:i+p]})^{k}'); i+=p*k
        else: lit+=t[i]; i+=1
    if lit: out.append(lit)
    return ' '.join(out)
if __name__=='__main__':
    for l in sys.stdin:
        p=l.split()
        print(' '.join(p[:-1]), '|', comp(p[-1]))
