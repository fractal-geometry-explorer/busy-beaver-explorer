import sys, pickle, collections, itertools
from fractions import Fraction
import canon, expt
res=pickle.load(open(sys.argv[1],'rb'))
byk=collections.defaultdict(list); bad=collections.Counter()
for key,v,r in res:
    if r is None or isinstance(r[0],str): bad[(r[0] if r else None)]+=1; byk[key].append((v,None,r)); continue
    byk[key].append((v,r[0],r[1]))
print('bad',dict(bad)); 
kid={k:i for i,k in enumerate(sorted(byk,key=repr))}
allk=set(byk)|{k2 for l in byk.values() for _,k2,_ in l if k2}
new=[k for k in allk if k not in byk]
print(len(byk),'keys tested;',len(new),'successor keys not among tested')
nfit=0; nun=0; nbadfit=0
for key in sorted(byk,key=repr):
    succ=collections.defaultdict(list)
    for v,k2,v2 in byk[key]:
        if k2 is None: continue
        succ[k2].append((v,v2))
    free=[i for i,e in enumerate(key[1]) if e is None]
    print('K%d %s'%(kid[key],canon.fmt(key,None)[:150]),' halts/none:',sum(1 for _,k2,_ in byk[key] if k2 is None))
    for k2,sm in sorted(succ.items(),key=lambda t:-len(t[1])):
        sm2=[(tuple(v[i] for i in free),w) for v,w in sm]
        f=expt.fit(sm2)
        tag='FIT' if isinstance(f,list) else ('under' if f=='under' else 'NOFIT')
        if tag=='NOFIT':
            # try splitting by residues of free counts mod m
            for mod in (2,3,4,6,8,12,24):
                cls=collections.defaultdict(list)
                for v,w in sm2: cls[tuple(x%mod for x in v)].append((v,w))
                fs=[expt.fit(c) for c in cls.values()]
                if all(x is not None for x in fs): tag='FIT mod %d (%d classes, %d under)'%(mod,len(cls),sum(1 for x in fs if x=='under')); break
        nfit+=tag.startswith('FIT'); nun+=tag=='under'; nbadfit+=tag=='NOFIT'
        print('   -> %s n=%d %s'%('K%d'%kid[k2] if k2 in kid else 'NEW '+canon.fmt(k2,None)[:120],len(sm),tag))
        if isinstance(f,list):
            print('        '+' ; '.join(' '.join(str(x) for x in row) for row in f))
print('fits',nfit,'under',nun,'nofit',nbadfit)
