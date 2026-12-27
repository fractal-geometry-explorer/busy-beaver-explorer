# epicomp: compress the block lists printed by epi.c into repeated units.
# A digit is a run of that many 1s followed by one 0 (9 = nine or more), z is one more 0.
# usage: python3 epicomp.py FILE
import sys
def comp(s):
    out=[];i=0;n=len(s);lit=''
    while i<n:
        best=None
        for u in range(1,31):
            w=s[i:i+u]
            if len(w)<u:break
            k=1
            while s.startswith(w,i+k*u):k+=1
            if k>=3 and (best is None or k*u>best[0]*best[1]+u): best=(k,u)
        if best:
            if lit: out.append(lit);lit=''
            k,u=best; out.append('(%s)^%d'%(s[i:i+u],k)); i+=k*u
        else: lit+=s[i]; i+=1
    if lit: out.append(lit)
    return ' '.join(out)
for l in open(sys.argv[1]):
    a=l.split()
    if len(a)>3: print(a[0],a[1],a[2],comp(a[3]))
