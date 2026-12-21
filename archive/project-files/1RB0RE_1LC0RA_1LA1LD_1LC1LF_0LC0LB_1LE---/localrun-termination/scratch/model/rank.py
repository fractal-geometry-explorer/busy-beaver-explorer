import model, itertools
from collections import Counter
def size(l,Y):
    Y=list(Y)
    while Y and Y[-1]==0: Y.pop()
    return l+sum(y+1 for y in Y)
stack=[]; viol=Counter(); ok=Counter()
orig=model.M
def M(q,t,l,Y):
    me=(q,t,l,size(l,Y))
    if stack:
        par=stack[-1]
        d=me[3]-par[3]
        key=(par[0],par[1],par[2] if par[2]<3 else 3, '->', q,t,l if l<3 else 3)
        (viol if d>=0 else ok)[(key, 'd>=0' if d>=0 else 'dec')]+=1
        if d>=0: viol[(key,'maxd',)] = max(viol[(key,'maxd',)], d)
    stack.append(me)
    try: return orig(q,t,l,Y)
    finally: stack.pop()
model.M=M
for k in range(0,7):
  for T in itertools.product(range(0,6),repeat=k):
    T=list(T)
    if T and T[-1]==0: continue
    M('B',2,2,T)
for k,v in sorted(viol.items(),key=str): print('NONDEC',k,v)
print(len(ok),'decreasing kinds')
