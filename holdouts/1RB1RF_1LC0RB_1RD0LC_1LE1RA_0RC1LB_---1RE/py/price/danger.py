# Port enters a pure digit block B (LSB first) followed by end word 01, then k calls arrive at B's low end.
# Which (B, k) let the port/marker reach the end word?  Also: halts?
import itertools, model, sys
from model import *
BIT2={0:'000',1:'010'}
hits=[]; ENDK=set()
olaw=model.law
def law2(op,toks):
    r=olaw(op,toks)
    if r[2]==len(toks) and not (op=='V' and toks==['01']): ENDK.add(1)
    return r
model.law=law2
n=int(sys.argv[1])
for bits in itertools.product((0,1),repeat=n):
    v=sum(b<<i for i,b in enumerate(bits))
    for k in range(0, 2**(n+1)):
        ENDK.clear()
        toks=[BIT2[b] for b in bits]+['01']
        try:
            t=model.applyP(toks)
            for _ in range(k): t=model.applyV(1,tok(''.join(t)))   # one call at a time
        except model.Halt: hits.append((bits,v,k,'HALT')); break
        except Exception as e: hits.append((bits,v,k,'ERR '+str(e)[:40])); break
        if ENDK: hits.append((bits,v,k,'end')); break
import collections
print('n',n,'cases reaching end:',len(hits))
print(collections.Counter(h[3][:4] for h in hits))
print('values of B that reach end:',sorted(set(h[1] for h in hits))[:40])
print('min k by value:',sorted(((h[1],h[2]) for h in hits))[:20])
