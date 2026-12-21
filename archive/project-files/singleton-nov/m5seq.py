import sys
from itertools import groupby
for l in sys.stdin:
    if '|' not in l: print(l.strip()); continue
    h,r=l.split('|',1)
    runs=[x for x in r.split()]
    out=[]
    for k,g in groupby(runs):
        n=len(list(g))
        a,b=k.split('.')
        tok=a if b=='2' else a+'.'+b
        out.append(tok+('^%d'%n if n>1 else ''))
    print(h.split()[0],' '.join(out))
