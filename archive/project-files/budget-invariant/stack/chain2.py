import itertools, pickle
from tab import run
C=range(0,10)
conts=[((),x) for x in 'TZ']+[((c,),x) for c in C for x in 'TZ']+[((c,d),x) for c in C for d in C for x in 'TZ']
X={'T':[(5,5)],'Z':[(0,5)]}
def key(p,ct): return (p+ct[0],ct[1])
want=set()
prefixes=[()]+[(a,) for a in C]+[(a,b) for a in C for b in C]
for p in prefixes:
    for ct in conts: want.add(key(p,ct))
want=sorted(want)
cf=[([(0,0)]+[(2,c) for c in cs]+X[x],[3,9]) for cs,x in want]
out=run(cf)
H={k:(o=='HALT') for k,o in zip(want,out)}
pickle.dump(H,open('chainH.pkl','wb'))
cls={}
for p in prefixes:
    sig=tuple(H[key(p,ct)] for ct in conts)
    cls.setdefault(sig,[]).append(p)
print(len(cls),'classes')
for sig,ps in sorted(cls.items(), key=lambda x:-len(x[1])):
    hs=[ct for ct,b in zip(conts,sig) if b][:8]
    print(len(ps), ps[:12], 'halting conts:', hs)
