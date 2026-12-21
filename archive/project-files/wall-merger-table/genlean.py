"""Lean theorems for merger entries: 0^inf D> (1000)^(x+6) W1 1000 W2 (1000)^(y+H) W3 (1000)^(z+6) R
run sweep by sweep until the ordinary form; one theorem per entry (start -> end)."""
import sys, itertools
sys.path.insert(0,'/home/user/w'); sys.path.insert(0,'/home/user/bbe/tools/py')
from mtab import *
def end_of(m, s):
    c = symtm.Config.parse(s); k = 0
    for i in range(80):
        c = symtm.run(m, c, sample, max_moves=40000, rotate=True); k += 1
        st = tstr(c.right); c = symtm.Config(c.left, c.state, c.right, 0)
        if STD.match(st): return k
    raise Exception('no std')
def theorem(m, name, s, doc):
    k = end_of(m, s); cnt = [0]
    def stop(x):
        if sample(x):
            cnt[0] += 1; return cnt[0] == k
        return False
    e = symtm.run(m, symtm.Config.parse(s), stop, max_moves=10**6, rotate=True)
    lean, _ = symtm.prove(m, name, s, str(e), doc=doc, rotate=True, count_first=True, max_seg=200)
    return lean, k
