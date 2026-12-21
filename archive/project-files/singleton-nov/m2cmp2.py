import sys,re,collections
import m2model
from m2cmp_parse import parse
lines=[l.rstrip('\n') for l in open(sys.argv[1]) if l.startswith('->') and l.rstrip().endswith(' 0 4 0F0')]
struct_bad=[];diffs=collections.Counter();n=0
for a,b in zip(lines,lines[1:]):
    t0,xs,marks,phase,_=parse(a); t1,ys,mk1,ph1,_=parse(b)
    xs2=list(xs);mk2=list(marks);ph2=dict(phase)
    t,ev=m2model.run1(xs2,mk2,ph2)
    if not(mk2==mk1 and len(xs2)==len(ys)): struct_bad.append((t0,ev,xs[-12:],ys[-12:]));continue
    n+=1
    d=tuple((i-len(ys),q-p) for i,(p,q) in enumerate(zip(xs2,ys)) if p!=q)
    diffs[(ev[0] if isinstance(ev,tuple) else ev,ev[1] if isinstance(ev,tuple) and ev[0]=='E2' else 'odd',)+tuple(sorted(set(x[1] for x in d)))]+=1
print('struct ok',n,'bad',len(struct_bad))
for k,v in diffs.most_common(15): print(v,k)
for s in struct_bad[:6]: print(s)
