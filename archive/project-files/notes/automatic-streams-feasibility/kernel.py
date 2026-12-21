import sys
from collections import Counter
def kernel(s,b,minlen=48,maxdepth=14):
    # classes of subsequences s[b^i n + j], compared on their first minlen terms
    out=[]; seen=set()
    for i in range(maxdepth):
        p=b**i
        if len(s)//p<minlen: break
        for j in range(p): seen.add(s[j::p][:minlen])
        out.append(len(seen))
    return out
for line in sys.stdin:
    raw=line.strip()
    if not raw: continue
    # pair the letters into calls: Xy
    calls=[raw[i:i+2] for i in range(0,len(raw)-1,2)]
    ok=all(c[0].isupper() and c[1].islower() for c in calls)
    al=Counter(calls); names={c:chr(48+k) for k,c in enumerate(sorted(al))}
    s=''.join(names[c] for c in calls)
    print('calls',len(calls),'pure pairs',ok,'alphabet',dict(al))
    print(' first 120:',' '.join(calls[:120]) if len(al)<8 else '')
    for b in (2,3,4,5): print('  base',b,'kernel classes by depth',kernel(s,b))
    # run-length view
    rl=[];
    for c in calls:
        if rl and rl[-1][0]==c: rl[-1][1]+=1
        else: rl.append([c,1])
    print(' runs',len(rl),'first 60:',' '.join('%s^%d'%(a,n) for a,n in rl[:60]))
