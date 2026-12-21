import sys, collections
sys.path.insert(0,'.')
import frontmap as F, carry as C
ls = F.level_state(F.START)
E, tail = ls[3][1:], ls[4]
mins=collections.defaultdict(lambda:10**9)
for k in range(int(sys.argv[1])):
    n=len(E)
    for i,(a,b) in enumerate(E):
        fe=min(n-i,7)
        if a>=1: mins[(fe,min(b,2))]=min(mins[(fe,min(b,2))],a)
    E, tail = C.rulecarry(E, tail) or C.tmcarry(E, tail)
for k in sorted(mins): print(k,mins[k])
print(E,tail)
