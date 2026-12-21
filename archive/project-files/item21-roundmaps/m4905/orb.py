import sys, time, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py')
from roundmap import nxt
import model
N=int(sys.argv[1]); bl=[0,0,2]; seq=[tuple(bl)]
for r in range(60): bl=nxt(bl); seq.append(tuple(bl))
# first index from which the model handles rounds
for i,b in enumerate(seq[:40]):
    s=('A',b)
    try:
        for k in range(1000):
            s,lab=model.step(s)
            if s is None or s[0]=='A': break
        ok = s is not None and s[0]=='A' and s[1]==seq[i+1]
    except model.Stuck as e:
        ok='STUCK '+str(e)[:50]
    print(i,b,ok)
