import sys, pickle, re, time
sys.path.insert(0,'.')
exec(open('wcheck.py').read().split("widgets=open(wfile)")[0])
from fix import run
from realstates import collect
widgets=open(wfile).read().split()
L=RLang(build(widgets)); L.ignore_empty=True
res=run(L,top); print(res[0], res[1] if res[0]=='BAD' else '', len(L.A))
t0=time.time(); real=collect(L,7,8,int(sys.argv[3])); print('real',len(real),'%.0fs'%(time.time()-t0))
A=L.A; fake=[q for q in A if q not in real]
print('A',len(A),'fake',len(fake))
from collections import Counter
cnt=Counter()
for q in fake:
    y=L.why.get(q)
    par=[z for z in (y or [])[1:] if isinstance(z,tuple) and len(z)==2 and isinstance(z[0],frozenset)]
    if all(p in real for p in par):
        def tk(q): return ''.join(zparse(L.wit.get(q,L.rep.get(q)) or '?')[1])[:70]
        print('REAL->FAKE', y[0] if y else None, '| child:', tk(q), '| parents:', [ ''.join(zparse(real[p])[1])[:70] for p in par])
