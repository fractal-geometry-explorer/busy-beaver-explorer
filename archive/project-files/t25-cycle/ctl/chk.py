import sys, collections
from fa import *
K=int(sys.argv[1]); LR=sys.argv[2]; LL=sys.argv[3]; files=sys.argv[4:]
DR=reverse_dfa(LR); DL=reverse_dfa(LL)
print('dfa sizes', DR[0], DL[0])
def first_bad(D, s):
    # returns cells of rest (beyond window K) if dead
    cells=[int(c) for c in s] if s!='-' else []
    q=run_in(D, cells[K:])
    return q
bad=collections.Counter(); ex={}
n=0
for f in files:
    for line in open(f):
        p=line.split()
        if len(p)<3: continue
        st,l,r=p; n+=1
        for side,D,s in (('R',DR,r),('L',DL,l)):
            if first_bad(D,s)==-1:
                # find the shortest bad suffix to show
                cells=[int(c) for c in s][K:]
                q=0; j=len(cells)
                while j>0:
                    j-=1; q=D[1][(q,cells[j])]
                    if q==-1: break
                key=(side, ''.join(map(str,cells[max(0,j-12):j+24])))
                bad[(side,st)]+=1; ex.setdefault(key,0); ex[key]+=1
print(n, dict(bad))
for k,v in sorted(ex.items(), key=lambda kv:-kv[1])[:25]: print(v,k)
