# Does a machine return to DeepMind PR 108's single stack mode M0 (state q reading 0 between two
# stacks of blocks 1^(d+1) 0^(1..4)) from random M0 configurations, as 1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA does?
import random,sys
def parse(s,mir):
    T={};st="ABCDEF"
    for i,g in enumerate(s.split('_')):
        for b in (0,1):
            t=g[3*b:3*b+3]
            T[(st[i],b)]=None if t[2]=='-' else (int(t[0]),(1 if t[1]=='R' else -1)*(-1 if mir else 1),t[2])
    return T
def enc(S):  # list of (d,b) -> symbols outward
    out=[]
    for d,b in S: out+= [1]*(d+1)+[0]*(1+b%4)
    return out
def okside(cells):  # cells outward, finite, rest blank; tail of enc(S) form: 1^a then (0^k 1^(m>=1))* then zeros
    i=0;n=len(cells)
    while i<n and cells[i]==1: i+=1
    while i<n:
        j=i
        while j<n and cells[j]==0: j+=1
        if j==n: return True
        if not 1<=j-i<=4: return False
        k=j
        while k<n and cells[k]==1: k+=1
        i=k
    return True
def m0(tape,pos,lo,hi):
    if tape.get(pos,0)!=0: return False
    L=[tape.get(p,0) for p in range(pos-1,lo-1,-1)]; R=[tape.get(p,0) for p in range(pos+1,hi+1)]
    return okside(L) and okside(R)
def trial(T,q0,rng,limit=200000):
    L=[(rng.randrange(5),rng.randrange(4)) for _ in range(rng.randrange(1,5))]
    R=[(rng.randrange(5),rng.randrange(4)) for _ in range(rng.randrange(1,5))]
    l=enc(L)[1:]; r=enc(R)[1:]   # tails
    tape={};pos=0
    for i,c in enumerate(l): tape[-1-i]=c
    for i,c in enumerate(r): tape[1+i]=c
    lo,hi=-len(l)-1,len(r)+1; q=q0
    for step in range(1,limit):
        tr=T[(q,tape.get(pos,0))]
        if tr is None: return 'halt'
        w,d,q=tr; tape[pos]=w; pos+=d; lo=min(lo,pos);hi=max(hi,pos)
        if q==q0 and tape.get(pos,0)==0: return "back" if m0(tape,pos,lo,hi) else "lost"
    return 'lost'
rng=random.Random(7)
for M in sys.argv[1:]:
    best=None
    for mir in (False,True):
        T=parse(M,mir)
        for q0 in "ABCDEF":
            res=[trial(T,q0,rng) for _ in range(150)]
            score=res.count('back')+res.count('halt')
            if best is None or score>best[0]: best=(score,mir,q0,res.count('halt'))
    print(M,'best: %d/150 return-or-halt (mirror=%s, state %s, halts %d)'%best,flush=True)
