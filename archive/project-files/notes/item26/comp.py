import sys,functools,itertools
sys.path.insert(0,'/mnt/project-files/notes/item26')
from trans import trans
@functools.lru_cache(None)
def tau(s,c,form,v):
    m=1<<(s-1); r=trans(s,0,c+2*m,form,v)
    return r[1] if isinstance(r[0],int) else None
TEST=[('v',v) for v in range(1,30)]+[('A',w) for w in range(4,40,4)]
def sig(f): return tuple(f(x) for x in TEST)
ID=sig(lambda x:x)
base={}
for s in range(1,5):
    for c in range(1<<(s-1)):
        base[(s,c)]=sig(lambda x,s=s,c=c: tau(s,c,*x))
def apply(t,x):
    return t[TEST.index(x)] if x in TEST else 'out'
def compose(t1,t2):  # t2 after t1
    return tuple(apply(t2,y) if y is not None and y in TEST else ('X',y) for y in t1)
# targets size 5
for c in range(16):
    tgt=sig(lambda x,c=c: tau(5,c,*x))
    found=[]
    for (k1,t1),(k2,t2) in itertools.product(base.items(),repeat=2):
        if compose(t1,t2)==tgt: found.append((k1,k2))
    for k1,t1 in base.items():
        if t1==tgt: found.append((k1,))
    print(5,c,found[:6])
