import random, walk
Pre=walk.Pre
I0='oooiiiiiiiiiioiii'; I1='iooiiiiiiiiiioiii'
def prof(w):
    e=0; out=[]
    for c in w: out.append(e); e+= -1 if c=='D' else 1
    return out
def S(w): return sum(2.0**e for e in prof(w))
def randf(L):
    e=-8; s=''
    while len(s)<L or e!=0:
        if e>=1: c='D'
        elif len(s)>=L: c=random.choice('oi')
        else: c=random.choice('Doi')
        s+=c; e+= -1 if c=='D' else 1
    return s
random.seed(5)
for trial in range(12):
    f=randf(random.randint(5,60)); I=random.choice([I0,I1])
    w=Pre+f+I
    E,ww=walk.epoch(w)
    assert ww is None
    n=len(Pre+f)
    # new frac part: E minus last 17
    newf=E[:-17]; newI=E[-17:]
    po=prof(Pre+f); pn=prof(E)
    changed=[k for k in range(n) if (Pre+f)[k]!=E[k] and ((Pre+f)[k]=='D')!=(E[k]=='D')]
    print(len(f), len(newf)-len(Pre+f), 'S_old %.3f S_new %.3f oldidx %.3f'%(S(Pre+f),S(newf),sum(2.0**pn[k] for k in range(n))), 'typechg',changed[:8], newI==I0 or newI==I1, E[n:-17])
print('S(Pre)=%.4f'%S(Pre))
random.seed(7)
mx=0
for trial in range(300):
    f=randf(random.randint(1,120)); I=random.choice([I0,I1])
    E,ww=walk.epoch(Pre+f+I); pn=prof(E); n=len(Pre+f)
    fr=sum(2.0**pn[k] for k in range(len(Pre),n)); tail=sum(2.0**pn[k] for k in range(n,len(E)-17))
    mx=max(mx,fr)
    if trial<5 or fr>0.05: print(len(f),'f-region %.5f tail %.4f'%(fr,tail), 'maxe_f', max(pn[len(Pre):n]) if n>len(Pre) else None)
print('max f-region',mx)
