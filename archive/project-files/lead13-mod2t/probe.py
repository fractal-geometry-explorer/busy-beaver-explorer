import sys
from functools import lru_cache
import fastx
sys.setrecursionlimit(10000)
CNT={}
@lru_cache(maxsize=None)
def exit_(k, L):
    if k == 0: return 1, 61, ()
    low, d = L[:k - 1], L[k - 1]
    n = add = 0; it=0; seen={}
    while True:
        n1, c1, low = exit_(k - 1, low)
        n += n1; a = d + c1; it+=1
        if a % 2:
            return n, add + (a-1)//2, low + ((a+1)//2,)
        if it in (10**3,10**4,10**5,10**6): print("level",k,"iter",it,"cycles",f"{n:.3e}","d",d,"a",a,flush=True)
        if it>=10**4:
            key=(low,a)
            if key in seen: print("STUCK level",k,"period",it-seen[key]); sys.exit()
            seen[key]=it
        d = a//2 + 3; add += a//2
ds=[26,13,9,6]
for e in range(30):
    n, add, low = exit_(len(ds), tuple(ds))
    new=fastx.left_chain(add, low); print("visit",e+1,add.bit_length(),flush=True); ds=new
