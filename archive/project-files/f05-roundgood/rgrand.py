import sys, random; sys.path.insert(0,'.')
import gen_starttwins as g, frames
fr,fa,st=frames.info(sys.argv[1]); t=g.table(fa)
random.seed(int(sys.argv[2])); N=int(sys.argv[3])
from collections import Counter
fail=Counter(); tot=Counter(); ex={}
for it in range(N):
    b1=random.choice(range(4,32,2))
    k=random.randint(1,3)
    l=[b1]+[random.randint(1,60) for _ in range(k)]
    bad=None
    for n in range(1,2*b1+3):
        z=g.round_from(t,l,g.ins_at(n),cap=3*10**6)
        if z[0]=='cap': bad='cap';break
        if not (z[0]=='event' and g.in_run(z[2],z[3])): bad=(z[0],n);break
    if bad=='cap': continue
    tot[b1]+=1
    if bad: fail[b1]+=1; ex.setdefault(b1,(l,bad))
for b in sorted(tot): print(b, fail[b],'/',tot[b], ex.get(b,''))
