"""For tripmac.cpp: PRE.Rk, per state of the R DFA of mkdfas.py (L1, last kR cells): 100 + 10k + t for a run state
('R', k) of L1 with t trailing 1s among the last kR cells, else 0.  usage: mkrk.py kR PRE"""
import sys
import os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import langs
kR=int(sys.argv[1]); out=sys.argv[2]
d1,acc1,Q1,dead=langs.LANGS['L1']()
S={}; Q=[]; D=[]
def sid(x):
    if x not in S: S[x]=len(Q); Q.append(x)
    return S[x]
sid((0,(0,)*kR)); i=0
while i<len(Q):
    a,w=Q[i]; D.append([sid((d1[a][b],(w+(b,))[-kR:] if kR else ())) for b in (0,1)]); i+=1
with open(out+'.Rk','w') as f:
    for a,w in Q:
        x=Q1[a]; code=0
        if isinstance(x,tuple) and x[0]=='R':
            t=0
            for b in reversed(w):
                if b==1: t+=1
                else: break
            code=100+10*x[1]+t
        f.write(f"{code}\n")
print(len(Q))
