import sys
sys.argv=['x', sys.argv[1], '0', sys.argv[2]]
exec(open('/tmp/mg/absx.py').read().split('if __name__')[0])
# non-anchored only: start from a typical marker state; bottoms never offered
BIGR=BIG
init=[(False, (BIGR, '1', BIGR), True, (BIGR,)), (False, (BIGR,'0',BIGR), False, ())]
C.add((BIGR,'D'))
RACT.add(BIGR)
ok=explore(init, tlimit=float(sys.argv[3]), maxstates=60000)
import collections
print("closed" if ok else "not closed", len(states), 'C', len(C), 'RACT', sorted(RACT,key=str), 'problems', len(log))
L=collections.Counter(len(s[1]) for s in states); print(sorted(L.items()))
for c in sorted(C, key=len)[:60]: print('  C', " ".join(('t+' if x == BIG else 't%d' % x[1]) if i % 2 == 0 else x for i, x in enumerate(c)))
