from ret import run, D, tok
import random, re
from collections import Counter
random.seed(5); H=[]; C=Counter()
for _ in range(100000):
    ws=[random.choice(['D','D','10','1']) for _ in range(random.randint(0,12))]
    ts=[('D%d'%random.choice([0,0,1,2,3,4,7])) if w=='D' else w for w in ws]
    s=' '.join(ts)
    if re.search(r'(^| )10 D0 1 10( |$)', s): continue
    r=''.join(D(int(t[1:])) if t[0]=='D' else t for t in ts)
    res=run(r, 10**6); C[res[0]]+=1
    if res[0]!='exit': H.append(s)
print(C); print(H[:10])
