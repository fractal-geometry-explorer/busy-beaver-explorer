from ret import run, D, tok
import itertools, re
from collections import Counter
W=[D(0),D(1),D(2),D(3),'10']; C=Counter(); H=[]; maxsteps=0; sk=Counter()
for n in range(0,7):
    for ws in itertools.product(range(5),repeat=n):
        r=''.join(W[i] for i in ws); res=run(r)
        if res[0]!='exit': H.append((res[0],' '.join(tok(r)))); continue
        maxsteps=max(maxsteps,res[3]); C[res[1]]+=1
        out=res[2][1:] if res[1]=='B' else res[2]
        t=tok(out); s=re.sub(r'(D\d+ ?)+','D ',' '.join(t)).split()
        ok = all(x in ('D','10') for x in s)
        sk[(res[1],ok)]+=1
print(C, 'maxsteps', maxsteps, 'nonexit', len(H), H[:5]); print(sk)
F=Counter()
for n in range(0,6):
    for ws in itertools.product(range(5),repeat=n):
        r=''.join(W[i] for i in ws); res=run(r)
        out=res[2][1:] if res[1]=='B' else res[2]
        t=tok(out)
        if all(x=='10' or x.startswith('D') for x in t): continue
        rk=re.sub(r'D\d+','D',' '.join(tok(r))); ok=re.sub(r'D\d+','D',' '.join(t))
        F[(rk[:20],res[1],ok[:24])]+=1
for k,v in F.most_common(12): print(v,k)
