import random,itertools
def Z(o): return [0]*(o-1)+[1]
def sweep(a,w):
    # returns new a, new w (w nonempty, has an even digit)
    p=max(i for i,x in enumerate(w) if x%2==0)
    b=w[p]; odds=w[p+1:]
    left=w[:p]
    tail=[]
    for o in odds: tail+=Z(o)
    if p==0:
        aa=a+(2 if b==0 else 1); mid=[] if b==0 else [0]*(b-1)+[1]
        return aa, mid+tail+[1]
    l=left[:-1]; x=left[-1]+(2 if b==0 else 1)
    mid=[] if b==0 else [0]*(b-1)+[1]
    return a, l+[x]+mid+tail+[1]
def run(w,cap=10**6):
    a=0;n=0
    while any(x%2==0 for x in w):
        a,w=sweep(a,w); n+=1
        if n>cap or len(w)>4000: return None
    return n,a,w
random.seed(1)
data=[]
for it in range(3000):
    w=[random.randint(0,4) for _ in range(random.randint(1,6))]
    r=run(w)
    if r: data.append((w,r[0]%2,r[1]%2))
names=["1","len","sum","#0","#even>=2","sum i*w","last%2","sum w//2","#even","sum(i*(w%2))"]
def feats(w):
    return [1,len(w)%2,sum(w)%2,w.count(0)%2,sum(1 for x in w if x%2==0 and x>0)%2,sum(i*x for i,x in enumerate(w))%2,w[-1]%2,sum(x//2 for x in w)%2,sum(1 for x in w if x%2==0)%2,sum(i*(x%2) for i,x in enumerate(w))%2]
F=len(names)
for target in (1,2):
    for mask in range(1,1<<F):
        if all(sum(feats(w)[i] for i in range(F) if mask>>i&1)%2==d[target] for d in data for w in [d[0]]):
            print(["N","B"][target-1],"=", " + ".join(names[i] for i in range(F) if mask>>i&1)); break
print(len(data))
