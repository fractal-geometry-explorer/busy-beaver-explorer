# 116343 naming. Excursion from w A> 0^inf to next "w' A> 0^inf". Collect right tapes R seen with A reading 1 1.
import sys, itertools
from collections import defaultdict
M="1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---"
T={}
for i,g in enumerate(M.split('_')):
    for r in (0,1):
        t=g[3*r:3*r+3]
        T[('ABCDEF'[i],r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
def exc(w, rec):
    pad=len(w)+5; tape=[0]*5+w+[0]*60; h=5+len(w); q='A'; st=0
    while st<100000:
        if q=='A' and st>0 and not any(tape[h:]): return 'ok'
        if h<0: return 'left'
        if q=='A' and tape[h]==1 and tape[h+1]==1:
            R=''.join(map(str,tape[h:])).rstrip('0'); Lr=''.join(map(str,tape[:h])).lstrip('0')
            rec[R].add(Lr[-12:])
        t=T[(q,tape[h])]
        if t is None: return 'HALT'
        tape[h]=t[0]; h+=t[1]; q=t[2]; st+=1
    return 'max'
rec=defaultdict(set); res=defaultdict(int)
N=int(sys.argv[1])
for L in range(1,N+1):
    for bits in itertools.product((0,1),repeat=L):
        if bits[0]==0: continue
        res[exc(list(bits),rec)]+=1
print(dict(res))
for R,Ls in sorted(rec.items(), key=lambda x:(len(x[0]),x[0])):
    print(R, len(Ls), sorted(Ls)[:6])
