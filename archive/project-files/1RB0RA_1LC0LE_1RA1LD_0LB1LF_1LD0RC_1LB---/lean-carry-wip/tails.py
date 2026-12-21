import sys, collections
sys.path.insert(0,'.')
import frontmap as F, carry as C
from lean_carry_model import lean_carry
ls = F.level_state(F.START)
E, tail = ls[3][1:], ls[4]
small=collections.Counter(); evs=[]
for k in range(int(sys.argv[1])):
    # the smallest suffix containing all levels with b<=1 and a<6
    idx=[i for i,(a,b) in enumerate(E) if b<=1 and a<6]
    if idx:
        small[(len(E)-idx[0], tuple(E[idx[0]:]), tail)]+=1
    m=lean_carry(E)
    r=C.rulecarry(E,tail)
    if m is None: evs.append((k,E[-6:],tail))
    E, tail = r if r is not None else C.tmcarry(E, tail)
for x,n in sorted(small.items(), key=lambda t:-t[1])[:40]: print(n,x)
print(len(small))
for e in evs: print(e)
