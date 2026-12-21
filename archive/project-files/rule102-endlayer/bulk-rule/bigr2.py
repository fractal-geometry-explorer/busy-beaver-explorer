import pickle,collections,sys
from g import *
from bigr import cls,seen
def c2(x): 
    c=cls(x); return c if not (x[1]==3 and x[0] in (1,3)) else str(x[0])
pre=collections.Counter(); nx=collections.Counter()
for t in seen:
    for i in range(1,len(t)-1):
        if not regular(t[i]): 
            pre[(cls(t[i]),c2(t[i-1]))]+=1; nx[(cls(t[i]),c2(t[i+1]))]+=1
print('prev');[print(' ',k,v) for k,v in sorted(pre.items())]
print('next');[print(' ',k,v) for k,v in sorted(nx.items())]
