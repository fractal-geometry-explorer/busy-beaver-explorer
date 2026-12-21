import sys, pickle, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlayer import fmt, END, regular
seen = pickle.load(open('seen300k.pkl','rb'))
def cls(x):
    m,s=x
    if s==3:
        if m%2: return {1:'1',3:'3'}.get(m,'O'+str(m%4))
        return {2:'2',4:'4'}.get(m,'E'+str(m%4))
    return f'{m}_{s}' if s!=END else f'{m}$'
c=collections.Counter()
for t in seen:
    if (1,0) not in t[1:]: continue
    k=max(i for i,x in enumerate(t) if x==(1,0))
    j=k-1
    while j>=0 and regular(t[j]): j-=1
    c[(cls(t[j]) if j>=0 else 'FRONT', ' '.join(cls(x) for x in t[j+1:k]), ' '.join(cls(x) for x in t[k:]))]+=1
for k,v in sorted(c.items(),key=lambda x:-x[1]): print(v,k)
