from ret import run, D, tok
import itertools
W=[D(0),D(1),D(2),D(3),'10','1']; N=['D0','D1','D2','D3','10','1']
H=[]
for n in range(0,7):
    for ws in itertools.product(range(6),repeat=n):
        res=run(''.join(W[i] for i in ws))
        if res[0]!='exit': H.append(tuple(N[i] for i in ws))
# minimal: no proper contiguous factor (prefix) is halting; report shortest
H.sort(key=len); mins=[]
for h in H:
    if not any(len(m)<=len(h) and h[:len(m)]==m for m in mins): mins.append(h)
print(len(H)); 
for m in mins[:30]: print(' '.join(m))
print(len(mins))
