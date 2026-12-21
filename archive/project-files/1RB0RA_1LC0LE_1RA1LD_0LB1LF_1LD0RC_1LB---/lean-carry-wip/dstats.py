import sys, collections
sys.path.insert(0,'.')
import frontmap as F, carry as C
ls = F.level_state(F.START)
E, tail = ls[3][1:], ls[4]
print('start', E, tail)
seen=collections.Counter(); minab=collections.defaultdict(lambda:10**9)
pre=collections.Counter()
for k in range(int(sys.argv[1])):
    r = C.rulecarry(E, tail)
    if r is None: r = C.tmcarry(E, tail); pre['tm']+=1
    E, tail = r
    n=len(E)
    for i,(a,b) in enumerate(E):
        fromend=n-i
        key=min(fromend,6)
        minab[(key,'a')]=min(minab[(key,'a')],a); minab[(key,'a+b')]=min(minab[(key,'a+b')],a+b)
        if a==0: seen[(key,'a0',b)]+=1
print(len(E),E[:3],E[-5:],tail, dict(pre))
for k in sorted(minab): print(k,minab[k])
for k in sorted(seen)[:40]: print(k,seen[k])
