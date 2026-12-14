# usage: python3 twovisit_synth.py MACHINE T K L|R SEED TRIALS KINDS   (T = turning phase at the primed pair, K = 4 or 8; KINDS: digits 1 doubled cell, 2 triple, 3 four cells)
# Synthetic merges with a consistent history: the head starts far right, travels left over random gas defects and
# arrives at the primed pair (0011 then a 0) in the turning phase T.  Then: does E2 come back to hc+K in the
# incoming state (retrace law)?  And what happens at the 000?
import sys,random
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from tm import parse
from collections import Counter
M,T0,K,dirc=sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[4]
T=parse(M)
if dirc=='R': T={k:(None if v is None else (v[0],-v[1],v[2])) for k,v in T.items()}
Tn='ABCDEF'.index(T0)
def build(dups,R=220,L=200):
    t=[]; v=0
    for i in range(L): t.append(v); v^=1
    if t[-1]!=1: t.append(1)
    base=len(t); t+=[0,0,1,1]; v=0
    for i in range(R):
        t.append(v)
        for k in range(dups.get(i,0)): t.append(v)
        v^=1
    return t,base+4
def is000(t,c): return t[c-1]==1 and t[c]==0 and t[c+1]==0 and t[c+2]==0 and t[c+3]==1
random.seed(int(sys.argv[5])); N=int(sys.argv[6]); kinds=sys.argv[7] if len(sys.argv)>7 else '1'
C=Counter(); ex=[]
for _ in range(N):
    k=random.randint(1,5); dups={}
    for i in random.sample(range(2,90),k): dups[i]=int(random.choice(kinds))
    t0,hc=build(dups)
    for s in range(6):
      for j in range(4):
        t=list(t0); p=len(t)-12+j; st=s; ok=True; inc={}; start=p
        for n in range(20000):
            tr=T[(st,t[p])]
            if tr is None or tr[1]!=-1 and n<12: ok=False; break
            if tr[1]!=-1: ok=False; break
            w,d,ns=tr; t[p]=w; p+=d; st=ns; inc[p]=st
            if p==hc or p<=1: break
        if not ok or p!=hc or st!=Tn: continue
        # E2
        refl=0; ld=-1; started=False; out=None; reach=p
        for n in range(200000):
            tr=T[(st,t[p])]
            if tr is None: out='HALT during excursion'; break
            w,d,ns=tr
            if d!=ld and d==-1 and started: refl+=1
            ld=d; t[p]=w; p+=d; st=ns; reach=max(reach,p)
            if p>hc+K+2: started=True
            if started and d==-1 and p==hc+K:
                law='same' if st==inc[hc+K] else 'shifted'
                res='?'
                for m in range(2000):
                    tr=T[(st,t[p])]
                    if tr is None: res='HALT'; break
                    w,d,ns=tr; t[p]=w; p+=d; st=ns
                    if p>hc+K+3: res='safe'; break
                    if p<hc-8 or p<=1: res="passes left"; break
                out=f'returns {law} (reflections {min(refl,3)}) then {res}'; break
            if p>len(t)-3 or p<=1: out="leaves"; break
        out=f'{out} | excursion {"reaches the origin" if reach>=start-1 else "short of the origin"}'
        C[out]+=1
        if out and 'HALT' in out and (len(ex)<4 or 'reflections 1' in out): ex.append((dups,s,j,out))
for k,v in C.most_common(): print(v,k)
for e in ex: print('EX',e)
