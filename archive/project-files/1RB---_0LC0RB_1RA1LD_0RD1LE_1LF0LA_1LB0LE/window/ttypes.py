import sys; sys.path.insert(0,'.')
from vx import VX,M1
from epochmap import counter
import collections
def types(X):
    X+='0'*((-len(X))%4); return ''.join({'0110':'d','0010':'d','1100':'D','0000':'z'}[X[i:i+4]] for i in range(0,len(X),4))
x=VX(M1); x.start()
while x.round_no<4*7: x.round()
prev=types(counter(x))
for e in range(7,int(sys.argv[1])):
    for _ in range(4): x.round()
    cur=types(counter(x))
    c=collections.Counter((prev[i],cur[i]) for i in range(len(prev)))
    bp=bc=0; worst=0
    for i in range(len(prev)):
        bp+= 1 if prev[i]=='D' else -1; bc+= 1 if cur[i]=='D' else -1; worst=min(worst,bc-bp)
    # balance of X_{e+1} prefixes: min over all prefixes
    b=0; mn=0; mnp=0
    for i,t in enumerate(cur):
        b+= 1 if t=='D' else -1
        if b<mn: mn,mnp=b,i
    print(e,'->',e+1,dict(c),'min(B_new-B_old) over old prefixes',worst,'| new: len',len(cur),'final B',b,'min B',mn,'at',mnp)
    prev=cur
