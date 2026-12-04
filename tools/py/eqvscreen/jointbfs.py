"""Joint breadth-first search over both trusted word maps, every parity: checks that X=(P,n) and Y=(w,u,q,k=n+delta)
step to corresponding states for both parities, and halt together."""
import sys, collections
from couple import X, Y
LIM=int(sys.argv[1]) if len(sys.argv)>1 else 2000
start=('', '', '10', 5, 1)
seen={start}; Q=collections.deque([start]); halts=0; bad=0; expanded=0; maxw=0
while Q and expanded<LIM:
    P,w,u,q,d=Q.popleft(); expanded+=1
    for r in (0,1):
        a=X.T(P,r); b=Y.entry(w,u,q,(r+d)%2)
        ah=not isinstance(a,tuple); bh=(not isinstance(b,tuple)) or len(b)!=4
        if ah or bh:
            if ah and bh and a=='HALT' and b[0]=='HALT': halts+=1
            else: bad+=1; print('MISMATCH',(P,w,u,q,d),r,a,b)
            continue
        P2,dd=a; q2,w2,u2,c=b
        num=3*d+c-dd
        if num%2: bad+=1; print('PARITY',P,w,r,num); continue
        s=(P2,w2,u2,q2,num//2)
        if s not in seen: seen.add(s); Q.append(s); maxw=max(maxw,len(P2))
print(f'expanded {expanded}, joint states {len(seen)}, joint halting entries {halts}, mismatches {bad}, longest word {maxw}')
diff=[s for s in seen if s[0]!=s[1]]
print('joint states with P != w:',len(diff), diff[:5]); print('deltas:',collections.Counter(s[4] for s in seen))
ym=collections.defaultdict(set); xm=collections.defaultdict(set)
for P,w,u,q,d in seen: ym[(w,u,q)].add((P,d)); xm[P].add((w,u,q,d))
print('Y states with >1 partner:',sum(len(v)>1 for v in ym.values()),'of',len(ym),'; X words with >1 partner:',sum(len(v)>1 for v in xm.values()),'of',len(xm))
for k,v in list(ym.items()):
    if len(v)>1: print('  Y',k,sorted(v)[:4]); break
