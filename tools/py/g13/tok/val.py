"""Check hyb.py against a stop-point log of st.c: usage  python3 val.py LOG  (set TM for the twin)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from hyb import *
lines=open(sys.argv[1]).read().split('\n')
def parse(line):
    Ls,Rs=line.split('|'); t=Ls.split(); n=int(t[0]); toks=[]
    for x in t[2:]:
        toks.append(['P',int(x[1:])] if x[0]=='P' else int(x))
    return n,toks,[int(x) for x in Rs.split()]
n,L,B=parse(lines[0])
import collections; kinds=collections.Counter()
for i,line in enumerate(lines[1:]):
    if not line.strip(): continue
    if line.startswith('HALT'): break
    k=estep(L,B)
    if k in ('open','start'): tm_until_estop(L,B)
    elif k.startswith('stuck'): tm_until_estop(L,B)
    kinds[k]+=1
    n2,L2,B2=parse(line)
    if L!=L2 or B!=B2:
        print('MISMATCH at',i,k,L[-6:],B,'vs',L2[-6:],B2); break
print(kinds)
