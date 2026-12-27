"""The trip table of table_check.py on random small lists, against one trip of the raw machine (lists.py).

usage: python3 table_random.py SEED COUNT     (from this folder)
Prints, for each rule, how often it agrees with the raw machine, and what the raw machine does where no rule applies.
"""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lists import run,render,parse
from table_check import step,trim
from collections import Counter
random.seed(int(sys.argv[1]));C=Counter();ex={}
for _ in range(int(sys.argv[2])):
    k=random.randint(1,5)
    a0=random.randint(2,9)
    L=[[random.randint(0,1),random.randint(0,5)] for _ in range(k)]
    if parse(render(a0,L))!=(a0,trim(L)) or trim(L)!=L: continue
    r=step(a0,L)
    out=None
    for ev in run(a0,L,200000,1):
        out=ev;break
    kind=out[0] if out else "none"
    if r is None:
        key=("no rule","raw "+kind)
    else:
        good= kind=="visit" and (out[2],trim(out[3]))==(r[1],r[2])
        key=(r[0],"agrees" if good else "MISMATCH raw "+kind)
    C[key]+=1;ex.setdefault(key,(a0,L,out))
for k_ in sorted(C): print(C[k_],*k_,"| e.g.",str(ex[k_])[:150])
