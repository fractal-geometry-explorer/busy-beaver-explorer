import sys
from tab import run
s=eval(sys.argv[1]); r=[]
from collections import Counter
W=Counter(); n0=Counter()
for i in range(int(sys.argv[2])):
    o=run([(s,r)])[0]
    if isinstance(o,str): print(i,o); break
    s,r=o
    if r: W[(s[0],tuple(r))]+=1
    for j,l in enumerate(s[1:],1):
        if l[0]==0: n0[(j,l)]+=1
print(i,len(s),s[:8]); print('walls',W.most_common(20)); print('n0 below top',n0.most_common(10))
