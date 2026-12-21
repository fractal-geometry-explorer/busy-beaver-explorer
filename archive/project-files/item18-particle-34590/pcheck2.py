import time
from psim import run
lines=[l for l in open('cb1e11.txt') if ':' in l]
def parse(l): return [x[1:] if x[0]=='.' else int(x) for x in l.split(':')[1].split()]
state=None; t0=time.time(); bad=0
for l in lines:
    cb=int(l.split()[1])
    r,nbn,toks=run(cb,start=state)
    assert nbn==cb,(nbn,cb)
    if toks!=parse(l): bad+=1; print('MISMATCH at cb',cb); break
    state=(cb,toks)
print('compared',len(lines),'bad',bad,'%.1fs'%(time.time()-t0))
