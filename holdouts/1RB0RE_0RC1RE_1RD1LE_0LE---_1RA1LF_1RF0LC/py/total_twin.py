"""The map `vstep` of lean/Total.lean against the machine, on random wall words (walls 1 with a gap behind them).

    python3 py/total_twin.py [words=60000]      # about 3 s

Every word: one visit by the machine, cell by cell, and by the map; same word, and a halt exactly where the map stops.
A wall is (s, g): the cell s and g copies of 10 behind it.  `sweep` answers (mode, d, walls) or 'hlt'.
"""
import random
import sys
from collections import Counter

T="1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC".split('_')
def enc(a,ws):
    s=[0,1]+[1,0]*a
    for x,g in ws: s += [x]+[1,0]*g
    return s
def parse(s):
    # s from head cell: 0 1 (10)^a ...
    while s and s[-1]==0: s.pop()
    if s[:2]!=[0,1]: return 'notword '+''.join(map(str,s))
    s=s[2:]+[0,0]; i=0; 
    def gap():
        nonlocal i; n=0
        while s[i:i+2]==[1,0]: n+=1;i+=2
        return n
    a=gap(); ws=[]
    while any(s[i:]): x=s[i]; i+=1; ws.append((x,gap()))
    return a,ws
def visit(a,ws,maxs=10**6):
    d={i:c for i,c in enumerate(enc(a,ws))}; p=0;q=5;lo=0;n=0
    while n<maxs:
        c=d.get(p,0); t=T[q][3*c:3*c+3]
        if t=='---': return 'HALT %d'%n
        d[p]=int(t[0]); p+= 1 if t[1]=='R' else -1; q=ord(t[2])-65; n+=1
        if p<lo:
            lo=p
            if q==5: return parse([d.get(i,0) for i in range(p,max(d)+1)]),n

    return 'long'
def sweep(ws):
    if not ws: return ('F',0,[(1,1)])
    (s,g),r=ws[0],ws[1:]
    if s==1: return 'bad' if g==0 else ('E',1,[(0,g-1)]+r)
    if g>0:
        m=g-1; o=sweep(r)
        if isinstance(o,str): return o
        M,d,w=o
        if M=='E': return ('E',1,[(1,m+d)]+w)
        if M=='F': return ('F',0,[(1,1+m+d)]+w)
        if m==0: return ('C',0,[(1,1+d)]+w)
        return ('F',0,[(1,m),(1,2),(0,d)]+w)
    if not r: return ('F',0,[(1,1)])
    (s,g),r=r[0],r[1:]
    if s==1: return 'bad' if g==0 else ('E',1+g,r)
    if g>0:
        b=g-1; o=sweep(r)
        if isinstance(o,str): return o
        M,d,w=o
        if M=='F': return ('E',2+b+d,w)
        if M=='E': return ('C',b+d,w)
        return ('E',b+1,[(1,2),(0,d)]+w)
    if not r: return ('F',0,[(1,1)])
    (s,g),r=r[0],r[1:]
    if s==1: return 'bad' if g==0 else ('C',0,[(0,g-1)]+r)
    if g>0: return 'hlt'
    if not r: return ('F',0,[(1,1)])
    (s,g),r=r[0],r[1:]
    if s==1: return 'hlt'
    return ('F',0,[(1,1),(0,g)]+r)
def step(a,ws):
    o=sweep(ws)
    if isinstance(o,str): return o
    M,d,w=o
    if M=='E': r=(a+1+d,w)
    elif M=='F': r=(0,[(0,a+1+d)]+w)
    else: r=(0,[(0,a),(1,2),(0,d)]+w)
    w=list(r[1])
    while w and w[-1]==(0,0): w.pop()
    return r[0],w
if __name__=="__main__":
    random.seed(5); C = Counter()
    for t in range(int(sys.argv[1]) if len(sys.argv) > 1 else 60000):
        ws=[]
        for _ in range(random.randint(0,9)):
            s=random.random()<random.choice([.15,.4]); ws.append((int(s),random.choice([1,1,2,3,7]) if s else random.choice([0,0,1,1,2,5])))
        a=random.choice([0,0,1,2,5]); x=step(a,ws); y=visit(a,ws)
        C[x if isinstance(x,str) else 'ok']+=1
        if x=='hlt': assert str(y).startswith('HALT'),(a,ws,x,y)
        else: assert x==y[0],(a,ws,x,y)
    print(C)
