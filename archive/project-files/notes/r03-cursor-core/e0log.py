"""Log the rounds in which state E reads 0 (the only transition that differs between the three core tables)."""
import sys, collections
from eng import engine, setup
class CT(dict):
    hits=0
    def __getitem__(s,k):
        if k==('E',0): CT.hits+=1
        return dict.__getitem__(s,k)
m=sys.argv[1]; N=float(sys.argv[2]); show=int(sys.argv[3]) if len(sys.argv)>3 else 30
e=setup(m); engine.T=CT(engine.T)
n=0; prev=' '.join(e.tokens()); cnt=0; kinds=collections.Counter()
while e.steps<N:
    CT.hits=0
    if not e.run_event(): print('HALT',e.steps); break
    n+=1; cur=e.tokens()
    if CT.hits:
        cnt+=1
        if cnt<=show: print(f'round {n} step {e.steps} E0x{CT.hits}\n   {prev[:300]}\n-> {" ".join(cur)[:300]}')
    prev=' '.join(cur)
print('rounds',n,'with E0',cnt,'steps',e.steps)
