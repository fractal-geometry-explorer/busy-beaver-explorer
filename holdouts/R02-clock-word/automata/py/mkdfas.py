"""Write the DFAs for tripchk: R = (word-language DFA state, last kR cells) read from the far end; E = run-length DFA
from the wall (complete).  usage: mkdfas.py MACHINE LANG kR rE cE mE OUTPREFIX"""
import sys
import os as _os
sys.path.insert(0,_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),'..','..','py'))
import clockx, clock, langs
m,lang=sys.argv[1],sys.argv[2]; kR,rE,cE,mE=map(int,sys.argv[3:7]); out=sys.argv[7]
d1,acc1,Q1,dead=langs.LANGS[lang]()
# R
S={}; Q=[]; D=[]
def sid(x):
    if x not in S: S[x]=len(Q); Q.append(x)
    return S[x]
sid((0,(0,)*kR)); i=0
while i<len(Q):
    a,w=Q[i]; D.append([sid((d1[a][b],(w+(b,))[-kR:] if kR else ())) for b in (0,1)]); i+=1
with open(out+'.R','w') as f:
    f.write(f"{len(D)}\n")
    for i,(a,w) in enumerate(Q): f.write(f"{D[i][0]} {D[i][1]} {1 if a in acc1 else 0} {1 if a in dead else 0}\n")
# E
def rundfa(r,c,m,P=0):
    def nxt(n): return n+1 if n+1<c else c+((n+1-c)%m)
    one=1 if 1<c else c
    def step0(x,b):
        if x==('w',): return ((),(b,one))
        hist,(s,n)=x
        if b==s: return (hist,(s,nxt(n)))
        return ((hist+((s,n),))[-r:] if r>0 else (),(b,one))
    def step(x,b):
        pf,y=x
        return ((pf+(b,)) if len(pf)<P else pf, step0(y,b))
    st={((),('w',)):0}; q=[((),('w',))]; D=[]; i=0
    while i<len(q):
        x=q[i]; row=[]
        for b in (0,1):
            y=step(x,b)
            if y not in st: st[y]=len(q); q.append(y)
            row.append(st[y])
        D.append(row); i+=1
    return D
P=int(sys.argv[8]) if len(sys.argv)>8 else 0
E=rundfa(rE,cE,mE,P)
with open(out+'.E','w') as f:
    f.write(f"{len(E)}\n"); [f.write(f"{a} {b}\n") for a,b in E]
C=clock.Clock(m); T=C.T
tab=''.join('---' if T[(s,b)] is None else f"{T[(s,b)][0]}{'R' if T[(s,b)][1]==1 else 'L'}{'ABCDEF'[T[(s,b)][2]]}" for s in range(6) for b in (0,1))
s=lambda x: ''.join(map(str,x)) or '-'
with open(out+'.M','w') as f:
    f.write(f"{tab} {s(C.plc)} {s(C.prc)} {C.Z} {C.Y} {C.h} {s(C.jcells(C.B0))}\n")
print('R',len(D),'E',len(E))
