import sys, random, collections; sys.path.insert(0,'.')
from group_macro import *
seed=int(sys.argv[1]); N=int(sys.argv[2]); K=int(sys.argv[3])
rnd=random.Random(seed); alpha=[(2,1),(2,3),(2,5),(3,4),(4,3)]
D=collections.Counter(); big=collections.Counter()
for t in range(N):
    gs=[]
    for i in range(rnd.randint(1,6)):
        gs.append(rnd.choice(alpha)); gs+=[(2,2)]*rnd.randint(0,3)
    e=rnd.choice([1,3]); Y=[Blank()] if e==1 else [0,1]*(e-1)+[Blank()]
    for k in range(K):
        y0=ystr(Y); r=core(gs)
        if r[0]=='ok': kind='end'; gs,Y,st=end_transition(r[1],Y)
        elif r[0]=='overflow':
            _,pre,g=r; gs,Y,st=overflow(pre,g,Y); continue
        else:
            kind='E'; _,P,rr=r
            reading=gcells(list(reversed(rr[:2])))+[0,1]*P+[1,1,1]
            ng,Y,st=local(reading,4,Y,ctxleft=len(rr)>2); gs=ng+rr[2:]
        y1=ystr(Y); i=0
        while i<min(len(y0),len(y1)) and y0[-1-i]==y1[-1-i]: i+=1
        d=len(y0)-i; toblank = (i<=1)
        D[(kind,min(d,30),toblank)]+=1
        if d>14 and not toblank: big[(y0[:d+2],y1[:len(y1)-i+2])]+=1
for k in sorted(D): print(k,D[k])
for k,n in big.most_common(15): print(n,k)
