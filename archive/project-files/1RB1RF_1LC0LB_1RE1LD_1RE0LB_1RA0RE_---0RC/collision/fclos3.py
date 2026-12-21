"""Closure of end fronts over one epoch after the collision: carries (A-sends that come out of the full block),
optional arrival of the pair 2 1, then E-visits.  Exact sends with zero words in front (an end may eat some).
A front is the end with its trailing base-3 words (1000/1001/1011, the row included) cut off; transitions are tried
on several tails."""
import sys, random, itertools
sys.path.insert(0,'/tmp/col')
from scaled import T, Halt
AD={'1000','1001','1011'}
PAD=12
def send(X, m, st):
    """X: end cells (str), m row words behind (then 1, blank). E: from the left through PAD zero words; A: enters X.
    returns X', m', zero words gained"""
    pre='0110'*PAD if st=='E' else '1101'*PAD
    t=bytearray(int(ch) for ch in pre+X); h=len(pre) if st=='A' else 0; s=0
    while h>=0:
        if h==len(t):
            if st=='F': m+=1; st='C'; h=len(t)-1; continue
            if m==0: raise Halt('row used up')
            t+=bytearray([1,0,0,1]); m-=1
        o=T[st][t[h]]
        if o is None: raise Halt('HALT')
        t[h],d,st=o[0],o[1],o[2]; h+=d; s+=1
        if s>10**6: raise Halt('long')
    if st not in 'BD': raise Halt('return in '+st)
    Y=''.join(map(str,t)); z=0
    while Y.startswith('0110'): Y=Y[4:]; z+=1
    if z==0: raise Halt('ate pad')
    while Y.endswith('1001'): Y=Y[:-4]; m+=1
    return Y, m, z-PAD
def front(X):
    ws=[X[i:i+4] for i in range(0,len(X),4)]
    j=len(ws)
    while j>0 and ws[j-1] in AD: j-=1
    return ''.join(ws[:j])
def show(X): return ' '.join(X[i:i+4] for i in range(0,len(X),4)) or '(none)'
def epoch(X, c, arr, N=3000):
    m=10**6; z=0
    for _ in range(c): X,m,dz=send(X,m,'A'); z+=dz
    if arr: X='11100010'+X
    fr=[]
    for j in range(N):
        X,m,dz=send(X,m,'E'); z+=dz
        if j>=N-200: fr.append(front(X))
    if len(set(fr))>40: return None, z, 'front not settled'
    return fr, z, X
random.seed(7)
tails=['']+[''.join(random.choice(sorted(AD)) for _ in range(random.randint(1,8))) for _ in range(5)]
CS=[int(a) for a in sys.argv[1].split(',')]
start=['110001000101']
todo=list(start); seen={s:None for s in start}; bad=[]; zstat={}
while todo:
    F=todo.pop()
    for tail in tails:
        for c in CS:
            for arr in (0,1):
                try: fr,z,info=epoch(F+tail,c,arr)
                except Halt as h: bad.append((show(F),show(tail),c,arr,str(h))); continue
                if fr is None: bad.append((show(F),show(tail),c,arr,info)); continue
                zstat[z]=zstat.get(z,0)+1
                for f in set(fr):
                    if f not in seen: seen[f]=(F,tail,c,arr); todo.append(f)
    print('checked',show(F),'fronts so far',len(seen),'bad',len(bad),flush=True)
print('FRONTS',len(seen))
for f,v in seen.items(): print('  ',show(f),' from ',v and (show(v[0]),v[2],v[3]))
print('zero words gained per epoch:',sorted(zstat.items()))
print('BAD',len(bad))
for b in bad[:40]: print('  ',b)
