"""phases.py: canonical visits of the accelerated run and the phase transitions between them.

A canonical visit (in the ws.Sim representation) is: state A, moving right, left stack = the two cells `0 1`, right
stack beginning with the words `1 0 0 6 4 5` (tokens: k = word 1^k 0) or `1 0 0 6 5`; the rest X is the level list.
Two kinds of moves are linear and are recognised for any number k of repetitions:
  drain^k : 6^a 00 b R           -> 6^(a-k) 00 (b+15k) R
  build^k : 6^K 4 6^C 00 d R     -> 6^(K+2k) 4 6^(C-3k) 00 (d+15k) R
Anything else between consecutive canonical visits is a phase transition, printed as  'before => after'."""
import sys
def parse(toks):
    out=[]
    for t in toks:
        if '^' in t: k,m=t.split('^'); out.append((int(k),int(m)))
        else: out.append((int(t),1))
    return norm(out)
def norm(X):
    out=[]
    for k,m in X:
        if m==0: continue
        if out and out[-1][0]==k: out[-1]=(k,out[-1][1]+m)
        else: out.append((k,m))
    return out
def lin_move(X,Y):
    X=list(X); Y=list(Y)
    # drain
    if len(X)>=3 and X[0][0]==6 and X[1]==(0,2) and X[2][1]==1:
        a=X[0][1]; b=X[2][0]
        for k in ([a-(Y[0][1] if Y and Y[0][0]==6 else 0)]):
            if 1<=k<=a and norm([(6,a-k),(0,2),(b+15*k,1)]+X[3:])==norm(Y): return 'drain',k
    if len(X)>=5 and X[0][0]==6 and X[1] in ((4,1),(4,2)) and X[2][0]==6 and X[3]==(0,2) and X[4][1]==1 and Y and Y[0][0]==6:
        K=X[0][1]; C=X[2][1]; d=X[4][0]; k2=Y[0][1]-K
        if k2>0 and k2%2==0:
            k=k2//2
            if 3*k<=C and norm([(6,K+2*k),X[1],(6,C-3*k),(0,2),(d+15*k,1)]+X[5:])==norm(Y): return 'build',k
    return None
def fmt(X,cut=10**6):
    return ' '.join((str(k) if m==1 else f"{k}^{m}") for k,m in X)
def canon(Lbits,R):
    if Lbits!='01': return None
    if R[:6]==['1','0','0','6','4','5']: return ('45',parse(R[6:]))
    if R[:5]==['1','0','0','6','5']: return ('5',parse(R[5:]))
    return None
if __name__=='__main__':
    prev=None
    for line in sys.stdin:
        p=line.split()
        c=canon(p[1],p[3:])
        if c is None: continue
        st=int(p[0])
        if prev is not None:
            mv=lin_move(prev[1][1],c[1]) if prev[1][0]=='45' and c[0]=='45' else None
            if prev[1]==c: mv='same'
            if mv is None:
                print(prev[0],prev[1][0],fmt(prev[1][1]),'=>',st,c[0],fmt(c[1]))
        prev=(st,c)
