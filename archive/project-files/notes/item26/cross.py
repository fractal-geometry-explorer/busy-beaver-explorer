"""Boundary crossings in the real run of T45: for every boundary between cells i-1 and i of the tape, the pairs
(state going right, state coming back left).  Runs the plain machine for N steps from blank and reports, for a
window of the tape at the end, the multiset of crossing pairs per boundary since time T0."""
import sys, collections
from call import T
N=int(float(sys.argv[1])); T0=int(float(sys.argv[2]))
tape=collections.defaultdict(int); pos=0; st=0
pend={}  # boundary -> state of last right crossing
pairs=collections.defaultdict(collections.Counter)
for t in range(N):
    r=T[(st,tape[pos])]
    if r is None: print('HALT',t); break
    tape[pos]=r[0]; np_=pos+r[1]; ns=r[2]
    if t>=T0:
        if r[1]==1: pend[np_]=ns           # crossed boundary np_ (between pos and np_) going right
        else:
            b=pos                          # crossed boundary pos going left
            if b in pend: pairs[b]['ABCDEF'[pend.pop(b)]+'ABCDEF'[ns]]+=1
    pos=np_; st=ns
lo=min(tape); hi=max(tape)
print(''.join(str(tape[i]) for i in range(lo,hi+1)))
for b in range(lo,hi+1):
    c=pairs.get(b)
    print(b-lo, tape[b-1] if b-1>=lo else '-', tape[b], dict(c) if c else '')
