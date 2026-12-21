import sys, random, itertools
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from collections import Counter
S='ABCDEF'
def blocks(c):
    s=''.join(map(str,c)).rstrip('0'); parts=s.split('0'); return [len(p) for p in parts]
def run(tl):
    cells=[0,1]*4+[1,1]+tail_cells(tl)+[0]*60
    pos=8; st=1; started=False; out=[]
    lim=8
    for n in range(100000):
        a=cells[pos]
        if st==5 and a==1: out.append('halt'); return out
        tr=T[(st,a)]; cells[pos]=tr[0]; pos+=tr[1]; st=tr[2]
        if pos<lim:
            out.append((lim,S[st],tuple(blocks(cells[lim:])[:5])))
            lim=pos  # next region boundary
            if st!=1: 
                # follow to end
                pass
        if pos<0: out.append(('exit',S[st])); return out
    return out
C=Counter()
for L in range(0,8):
    for tl in itertools.product(range(0,5),repeat=L):
        o=run(list(tl))
        C[tuple(x[1] if isinstance(x,tuple) and len(x)==3 else str(x) for x in o)]+=1
for k,v in sorted(C.items(),key=lambda kv:-kv[1])[:30]: print(v,k)
