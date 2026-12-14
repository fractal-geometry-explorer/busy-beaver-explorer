# usage: python3 gaschain.py MACHINE L|R COUNTS K GMAX N SEED XSTATE TSTATE [rev]
# Random gas beside a pre-primed cluster 001111: 1..K words drawn with their census hit counts (COUNTS, e.g.
# holdouts/1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---/retrace_word_counts.txt; rev reverses each word), gaps of 4..GMAX
# clean cells, N samples. A head from the far side turns at the pair as the off-rhythm head (XSTATE reading 1) and the
# next visits are followed; when the next head arrives in the turning phase (TSTATE reading 0) the tool notes whether
# the excursion after it reaches the turning point of the one before. States: B C for 1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---,
# C D for 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA, A B for the mirror 1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF with R.
import sys,os,random
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from tm import parse
from ptable import travel_sets
from collections import Counter
M,dirc,wf,K,GMAX,N,seed=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]),int(sys.argv[7]); XS,TS=sys.argv[8],sys.argv[9]
T=parse(M)
if dirc=='R': T={k:(None if v is None else (v[0],-v[1],v[2])) for k,v in T.items()}
TR,TL=travel_sets(T)
W=[];F=[]
REV=sys.argv[10:]==['rev']
for l in open(wf):
    if l.startswith('#') or not l.strip(): continue
    w,c=l.split(); w=w[::-1] if REV else w
    
    if '000' in w and w.count('0')==len(w): continue
    W.append(w); F.append(int(c))
def bg(t,n):
    for _ in range(n): t.append(1-t[-1])
random.seed(seed); C=Counter(); ex=[]
for _ in range(N):
    words=random.choices(W,F,k=random.randint(1,K)); gaps=[random.randint(4,GMAX) for _ in words]
    t0=[0]; bg(t0,80)
    if t0[-1]!=1: t0.append(1)
    hc=len(t0)+4; t0+=[0,0,1,1,1,1]
    for w,g in zip(words,gaps):
        bg(t0,g)
        if t0[-1]==int(w[0]): t0.append(1-t0[-1])
        t0+=[int(c) for c in w]
    bg(t0,200)
    for s in range(6):
      for j in range(4):
        t=list(t0); p=len(t)-10+j; st=s; start=p
        if (st,t[p]) not in TL: continue
        visits=[]; res='cap'; art=False; n0=True; reach=[]; cur=-1
        for n in range(300000):
            tr=T[(st,t[p])]
            if tr is None: res='HALT'; break
            w_,dd,ns=tr; t[p]=w_; p+=dd; st=ns
            if not n0 and p>=start-1: art=True
            cur=max(cur,p)
            if dd==-1 and p==hc:
                visits.append('ABCDEF'[st]+str(t[hc])); n0=False; reach.append(cur-hc); cur=-1
            if p<hc-30: res='left'; break
            if p>len(t)-3: res='right'; break
        if not visits or visits[0]!=XS+'1': continue
        extra=''
        if len(visits)>=3 and visits[1]==TS+'0': extra='E2 reach %+d vs E1 reach' % (reach[2]-reach[1])
        key=(tuple(visits[:3]),res,'reached start' if art else '', 'E2 reaches E1 turning point' if extra and reach[2]>=reach[1]-1 else ('E2 short' if extra else ''))
        C[key]+=1
        if res=='HALT' and not art and len(ex)<6: ex.append((list(zip(words,gaps)),'ABCDEF'[s],j,visits))
for k,v in C.most_common(30): print(v,k)
print('halts without reaching the start:'); 
for e in ex: print(' ',e)
