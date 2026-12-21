import itertools
from gen import events
H=[]
for n1 in range(0,7):
  for m1 in range(0,9):
    for rs in itertools.chain([[]],([a] for a in range(9)),([a,b] for a in range(9) for b in range(9))):
      for up in ([],[(2,3)],[(2,6)],[(0,4)],[(3,5)]):
        s=[(n1,m1)]+up
        ev=events(s,rs,maxst=10**5,maxev=1)
        if ev and ev[0][1]=='HALT': H.append((s,rs))
print(len(H))
from collections import Counter
print(Counter((tuple(s[0]),len(rs)) for s,rs in H).most_common(40))
for x in H[:40]: print(x)
