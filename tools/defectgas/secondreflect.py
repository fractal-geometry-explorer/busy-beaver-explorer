# usage: python3 secondreflect.py MACHINE L|R WORDS MIDDLE XSTATE [rev]   (rev reverses each word of WORDS)
# The second reflection at the cluster that sent a head out. Tape: background 10, then a pre-primed cluster 001111 whose
# pair cell is hc, a gap g1 (4..15), the word MIDDLE, a gap g2 (4..23), and a reflector word O from WORDS. A head starts
# on the far side in every state and phase, travels left, turns at hc as the off-rhythm head (XSTATE reading 1: B for
# 1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---, C for 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA, A for the mirror
# 1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF with R), and the run is followed through the next visits to hc.
# Prints the visit sequences and the halts that come before the head gets back to where it started (genuine halts).
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from tm import parse
from ptable import travel_sets
from collections import Counter
M,dirc,wf,mid,XS=sys.argv[1],sys.argv[2],sys.argv[3],sys.argv[4],sys.argv[5]
T=parse(M)
if dirc=='R': T={k:(None if v is None else (v[0],-v[1],v[2])) for k,v in T.items()}
TR,TL=travel_sets(T)
Ws=[l.split()[0][::-1] if sys.argv[6:]==['rev'] else l.split()[0] for l in open(wf) if l.strip() and not l.startswith('#') and set(l.split()[0])!={'0'}]
def bg(t,n):
    for _ in range(n): t.append(1-t[-1])
C=Counter(); ex=[]
for O in Ws:
  for g1 in range(4,16):
    for g2 in range(4,24):
      t0=[0]; bg(t0,60)
      if t0[-1]!=1: t0.append(1)
      hc=len(t0)+4; t0+=[0,0,1,1,1,1]
      for w,g in ((mid,g1),(O,g2)):
        bg(t0,g)
        if t0[-1]==int(w[0]): t0.append(1-t0[-1])
        t0+=[int(c) for c in w]
      bg(t0,120)
      for s in range(6):
        for j in range(4):
          t=list(t0); p=len(t)-10+j; st=s; start=p
          if (st,t[p]) not in TL: continue
          visits=[]; res='cap'; art=False; n0=True
          for n in range(100000):
            tr=T[(st,t[p])]
            if tr is None: res='HALT'; break
            w_,dd,ns=tr; t[p]=w_; p+=dd; st=ns
            if not n0 and p>=start-1: art=True
            if dd==-1 and p==hc: visits.append('ABCDEF'[st]+str(t[hc])); n0=False
            if p<hc-30: res='left'; break
            if p>len(t)-3: res='right'; break
          if not visits or visits[0]!=XS+'1': continue
          C[(tuple(visits[:3]),res,'reached start' if art else '')]+=1
          if res=='HALT' and not art: ex.append((O,g1,g2))
for k,v in C.most_common(20): print(v,k)
G=Counter((o,g1%4,g2%4) for o,g1,g2 in ex); print('genuine halts by (O, g1 mod 4, g2 mod 4):',sorted(G.items())); print('g1 values',sorted(set(e[1] for e in ex)))
