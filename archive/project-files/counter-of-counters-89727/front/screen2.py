import sys, random, collections, time; sys.path.insert(0,'.')
from group_macro import *
from bbtools.symtm import Halted
seed=int(sys.argv[1]); N=int(sys.argv[2]); K=int(sys.argv[3])
rnd=random.Random(seed)
alpha=[(2,1),(2,3),(2,5),(3,4),(4,3)]
res=collections.Counter(); ex={}; GT=collections.Counter(); NOV=[]
t0=time.time()
for t in range(N):
    gs=[]
    for i in range(rnd.randint(1,6)):
        gs.append(rnd.choice(alpha)); gs+= [(2,2)]*rnd.randint(0,3)
    gs=gs[::-1]  # nearest first irrelevant
    e=rnd.choice([1,3])
    gs0=list(gs)
    Y=[Blank()] if e==1 else [0,1]*(e-1)+[Blank()]
    nov=0; out='ok'
    try:
        for k in range(K):
            r=core(gs)
            for g in gs: GT[g]+=1
            if r[0]=='ok':
                gs,Y,st=end_transition(r[1],Y)
            elif r[0]=='overflow':
                _,pre,g=r; gs,Y,st=overflow(pre,g,Y); nov+=1
            elif r[0]=='Eend':
                _,P,rr=r
                reading=gcells(list(reversed(rr[:2])))+[0,1]*P+[1,1,1]
                ng,Y,st=local(reading,4,Y,ctxleft=len(rr)>2); gs=ng+rr[2:]
            else:
                out='stuck'; ex.setdefault('stuck',[]).append((fmt(list(reversed(gs0))),k,str(r)[:200])); break
    except Halted as h:
        out='HALT'; ex.setdefault('HALT',[]).append((fmt(list(reversed(gs0))),e,k))
    except Exception as x:
        out='exc:'+type(x).__name__; ex.setdefault(out,[]).append((fmt(list(reversed(gs0))),e,k,str(x)[:100]))
    res[(out, min(nov,9))]+=1; NOV.append(nov)
print('seed',seed,'tapes',N,'passes',K,'time %.0f'%(time.time()-t0))
for k,v in sorted(res.items()): print(k,v)
for k,v in ex.items(): print(k,len(v),v[:5])

print('max overflows',max(NOV))
print('group types',len(GT)); print(sorted(GT.items(), key=lambda x:-x[1])[:80])
print('max p',max(g[0] for g in GT),'max q',max(g[1] for g in GT))
