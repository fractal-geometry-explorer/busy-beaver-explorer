import sys, time, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py')
from roundmap import nxt
import model
N=int(sys.argv[1]); s=('A',(7,)); bl=[7]; labs=collections.Counter(); t=time.time(); mv=0
for r in range(N):
    while True:
        s,lab=model.step(s); labs[lab]+=1; mv+=1
        if s is None or s[0]=='A': break
    if s is None: print('HALT at round',r); break
    if r < int(sys.argv[2]):
        bl=nxt(bl)
        assert tuple(bl)==s[1], (r, bl, s)
print('rounds',r+1,'moves',mv,'time %.1f'%(time.time()-t),'bits',max(s[1]).bit_length())
print(labs)
