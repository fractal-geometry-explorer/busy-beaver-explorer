"""fast.py with detection of levels that never pass a wave (state repeats with no exit)."""
import sys
sys.path.insert(0,'/home/user/bbe/holdouts/1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/py')
from functools import lru_cache
class Stuck(Exception): pass
@lru_cache(maxsize=None)
def exit_(k, L):
    if k == 0:
        return 1, 61, ()
    low, d = L[:k - 1], L[k - 1]
    n = add = 0; seen=set()
    while True:
        n1, c1, low = exit_(k - 1, low)
        n += n1
        a = d + c1
        if a % 2:
            j = (a - 3) // 2
            return n, add + j + 1, low + (j + 2,)
        key=(low,a)
        if key in seen: raise Stuck(k)
        seen.add(key)
        d = a//2 + 3
        add += a//2
def left_chain(a, low):
    ps = list(low)
    while True:
        if a == 1: return None
        if a % 2:
            ps.append(a//2 + 1); a = a//2
        else:
            return ps + [a//2 + 3, a//2]
def events(ds, count):
    cyc = 0
    for _ in range(count):
        n, add, low = exit_(len(ds), tuple(ds))
        cyc += n
        new = left_chain(add, low)
        yield cyc, add, new
        if new is None: return
        ds = new
