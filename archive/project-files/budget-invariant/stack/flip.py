import random, sys
from tab import run
from canon import canon
random.seed(int(sys.argv[1]))
cf=[]
for _ in range(int(sys.argv[2])):
    s=canon([(random.choice([0,2,2,3,4,5,6,7]),random.choice([0,1,2,3,4,5,6,7,8,9,11])) for _ in range(random.randint(1,5))])
    cf.append((s,[]))
out=run(cf); n=0
from collections import Counter
mins=Counter()
for c,o in zip(cf,out):
    if isinstance(o,tuple) and o[1]:
        mins[min(o[1])]+=1
        if n<40: print(c[0],'->',o); n+=1
print(mins)
