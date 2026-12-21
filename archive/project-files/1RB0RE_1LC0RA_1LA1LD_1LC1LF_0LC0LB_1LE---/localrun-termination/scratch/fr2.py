import itertools
from fr import run
from collections import Counter
c1=Counter(); c2=Counter()
for L in range(0,9):
  for pre in itertools.product((1,2),repeat=L):
    for stop in ([],[0],[0,0],[0,1],[0,2],[0,5],[3],[4],[5],[6],[7],[3,1],[3,0],[4,2]):
      tl=list(pre)+stop+[3,1]
      ev,sep=run(tl)
      evs=[e for e in ev if type(e[0])==int]
      if not evs: c1[('noev',tuple(stop))]+=1; continue
      c1[(tuple(stop),evs[0][3])]+=1
      later=max([e[3] for e in evs[1:]]+[-99])
      c2[(tuple(stop),later)]+=1
print(sorted(c1.items()))
print(sorted(c2.items()))
