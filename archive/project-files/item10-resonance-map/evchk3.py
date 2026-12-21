import sys
from collections import Counter
from ev2 import epoch, Unknown, key
def rows(fn):
    for line in open(fn):
        if not line.startswith('E '): continue
        a,b=line.split(' : ',1)
        yield int(a.split()[1]), [tuple(map(int,x.split(':'))) for x in b.split('|')[0].split()]
R=list(rows(sys.argv[1])); c=Counter()
for k in range(0,len(R)-1,2):
    (cy,row),(cy2,nrow)=R[k],R[k+1]
    try: pr,T=epoch(row)
    except Unknown as e: c['unk_'+str(e)]+=1; continue
    if T!=cy2-cy: c['Tbad']+=1; continue
    lim=min(pr[-1][0],nrow[-1][0])-20
    a=[p for p in key(pr) if p[0]<lim]; b=[p for p in key(nrow) if p[0]<lim]
    c['ok' if a==b else 'bad']+=1
print(sys.argv[1],c)
