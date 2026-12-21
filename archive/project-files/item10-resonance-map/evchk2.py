import sys
from collections import Counter
from ev2 import epoch, Unknown, key
def rows(fn):
    for line in open(fn):
        if not line.startswith('E '): continue
        a,b=line.split(' : ',1); full=b.split('|')[1].strip()
        yield int(a.split()[1]), [tuple(map(int,x.split(':'))) for x in b.split('|')[0].split()]
R=list(rows(sys.argv[1])); c=Counter(); shown=Counter()
for k in range(len(R)-1):
    (cy,row),(cy2,nrow)=R[k],R[k+1]
    try: pr,T=epoch(row)
    except Unknown as e: c['unk_'+str(e)]+=1; continue
    if T!=cy2-cy: c['Tbad']+=1; continue
    lim=min(pr[-1][0],nrow[-1][0])-20  # compare common prefix
    a=[p for p in key(pr) if p[0]<lim]; b=[p for p in key(nrow) if p[0]<lim]
    if a==b: c['ok']+=1
    else:
        c['bad']+=1
        if shown['b']<4: shown['b']+=1; print(row[:10],'\n pred',a[:12],'\n act ',b[:12])
print(c)
