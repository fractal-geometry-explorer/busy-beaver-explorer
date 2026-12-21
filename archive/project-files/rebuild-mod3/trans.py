import sys
from collections import Counter
def k(W): return len(W)-len(W.rstrip('1'))
rows=[];ends=''
for l in open(sys.argv[1]):
    p=l.split()
    if not p or p[0]=='--': continue
    if p[0]=='END': ends+=p[1]; continue
    if p[0]=='HALT': print('HALT',l); continue
    rows.append((int(p[0]),int(p[1]),p[2],ends)); ends=''
c=Counter()
for a,b in zip(rows,rows[1:]):
    kind='reb' if b[1]<a[1] else 'step'
    c[(kind,b[3] or '-', k(a[2])%3, k(b[2])%3, 'same' if k(a[2])==k(b[2]) else 'diff')]+=1
for x in sorted(c): print(x,c[x])
print('events',len(rows),'last t %.4g'%rows[-1][0], 'k mod 3 counts',Counter(k(r[2])%3 for r in rows))
for a,b in zip(rows,rows[1:]):
    if not b[3] and k(a[2])%3!=k(b[2])%3: print('%d z%d->%d k%d->%d'%(a[0],a[1],b[1],k(a[2]),k(b[2])), a[2][-24:], b[2][-24:])
