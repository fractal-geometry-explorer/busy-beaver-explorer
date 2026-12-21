import sys,collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py')
from roundmap import nxt
bl=[0,0,2]; C=collections.Counter(); L=collections.Counter()
N=int(sys.argv[1])
def cls(x): return str(x) if x<8 else ('E' if x%2==0 else 'O')
for r in range(N):
    bl=nxt(bl)
    if r>20:
        C[tuple(cls(x) for x in bl)]+=1; L[len(bl)]+=1
print(L)
for k,v in C.most_common(60): print(v,' '.join(k))
print(len(C))
