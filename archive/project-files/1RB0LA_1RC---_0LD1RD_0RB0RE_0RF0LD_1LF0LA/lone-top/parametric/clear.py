exec(open('/tmp/gc/ext.py').read().split("if __name__")[0])
exec(open('/tmp/gc/rpn.py').read())
DE={'m':'0','1':'2','PM':'m','P0':'1','P2':'3','3':'F4'}
def inc(ws,d0):
    if d0 in ('0','2'): return list(ws),{'0':'1','2':'3'}[d0]
    rout=rpn([],list(ws))
    if d0=='1': return list(reversed(rout)),'2'
    p=rout[0]; rest=rout[1:]
    if p in ('0','2'): return list(reversed(rest))+[{'0':'1','2':'3'}[p]],'0'
    e=DE[p]; r2=rpn([],list(reversed([e]+rest)))
    return list(reversed(r2)),'0'
NS={'P0','P2','PM','F4'}
random.seed(5)
from collections import Counter
C=Counter(); worst={}
for t in range(3000):
    n=random.randint(3,12)
    while True:
        ws=[random.choice('12')]+[random.choice('m0123') for _ in range(n-1)]; d0=random.choice('0123')
        if invx(ws,d0): break
    r=oddx(ws,d0)
    if r[0]!='ok': C['bad']+=1; continue
    toks=r[1]; w,d=toks[:-1],toks[-1]
    if not any(x in NS for x in w): C[(len(ws)+1,0)]+=1; continue
    k=0
    while any(x in NS for x in w):
        w,d=inc(w,d); k+=1
        if k>1000: break
    worst[len(w)]=max(worst.get(len(w),0),k); C['prime']+=1
print(C['bad'],C['prime']); print(sorted(worst.items()))
