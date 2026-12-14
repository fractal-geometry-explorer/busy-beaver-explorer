"""Analyse sigc output: per letter (j, x, f mod 2m, sigma_in, sigma_out, content at next phase start)."""
import sys,re,collections
def val(s):
    m=re.fullmatch(r'cf(a*)',s)
    if m and len(m.group(1))>=2: return 'A%d'%len(m.group(1))
    m=re.fullmatch(r'c((?:fag)*)(fa)?',s)
    if m: return 'v%d'%(2*(len(m.group(1))//3)+(0 if m.group(2) else -1))
    return s
phases=[]; cur=None
for line in open(sys.argv[1]):
    f=line.split()
    if f[0]=='PHASE': cur=[]; phases.append(cur)
    else: cur.append(f)
rows=collections.Counter()
for P in phases:
    if len(P)<3: continue
    for k in range(len(P)-1):
        f=P[k]
        if f[0]!='L': continue
        j,x,nf,s,c=int(f[1]),int(f[2]),int(f[3]),f[4],f[5]
        s2=P[k+1][4] if P[k+1][0]=='L' else P[k+1][2]
        m=1<<(j-1)
        rows[(j,x,nf%(2*m),val(s),val(s2),c)]+=1
for r,c in sorted(rows.items(),key=lambda z:(z[0][0],z[0][1],z[0][2],z[0][3])): print(c,*r)
