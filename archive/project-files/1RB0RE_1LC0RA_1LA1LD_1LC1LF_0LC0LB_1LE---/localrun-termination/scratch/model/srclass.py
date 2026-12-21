from srtrace import *
from evf import parse
import itertools, collections
def blocks_after(tape, p):
    # tape from p-1 (head cell) : parse 1^l then blocks
    c=tape[p-1:]
    return parse(c)
res=collections.defaultdict(collections.Counter)
for tok in (1,2):
  for n in range(0,7):
    for Y in itertools.product(range(0,6),repeat=n):
        (s,st,kids),tape=sr(tok,list(Y))
        key=(tok,)+tuple(min(y,6) for y in Y[:3])
        res[(tok,Y[:2])][s]+=1
for k in sorted(res): 
    if len(res[k])>1 or 'A' in res[k] or 'B' in res[k]: print(k, dict(res[k]))
