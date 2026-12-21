import pickle,collections,sys
from g import *
seen=pickle.load(open('bfs300000.pkl','rb'))
def cls(x):
    m,s=x
    if s==END: return f'{m}$' if m<5 else ('O$' if m%2 else 'E$')
    if s==3:
        if m%2: return 'o1' if m%4==1 else 'o3'
        return 'e2' if m%4==2 else 'e0'
    return f'{m}_{s}'
pre=collections.Counter(); 
for t in seen:
    for i in range(1,len(t)):
        if t[i]==(3,2): pre[(cls(t[i-1]), len(t)-i)]+=1
for k,v in sorted(pre.items()): print(k,v)
