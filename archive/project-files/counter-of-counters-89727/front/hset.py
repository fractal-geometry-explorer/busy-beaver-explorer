import sys, random, collections; sys.path.insert(0,'.')
from group_macro import *
seed=int(sys.argv[1]); N=int(sys.argv[2]); K=int(sys.argv[3])
rnd=random.Random(seed); alpha=[(2,1),(2,3),(2,5),(3,4),(4,3)]
HS=collections.Counter(); CUT=collections.Counter()
for t in range(N):
    gs=[]
    for i in range(rnd.randint(1,6)):
        gs.append(rnd.choice(alpha)); gs+=[(2,2)]*rnd.randint(0,3)
    e=rnd.choice([1,3]); Y=[Blank()] if e==1 else [0,1]*(e-1)+[Blank()]
    orig=None
    for k in range(K):
        r=core(gs)
        if r[0]=='ok': gs,Y,st=end_transition(r[1],Y)
        elif r[0]=='overflow':
            _,pre,g=r; gs,Y,st=overflow(pre,g,Y); orig=ystr(Y); continue
        else:
            _,P,rr=r
            reading=gcells(list(reversed(rr[:2])))+[0,1]*P+[1,1,1]
            ng,Y,st=local(reading,4,Y,ctxleft=len(rr)>2); gs=ng+rr[2:]
        if orig is None: continue
        ys=ystr(Y); i=0
        while i<min(len(ys),len(orig)) and ys[-1-i]==orig[-1-i]: i+=1
        h=ys[:len(ys)-i]; HS[h]+=1
        CUT[orig[:len(orig)-i][-8:]]+=1
print(len(HS)); 
for h,n in HS.most_common(60): print(n,repr(h))
print('cut contexts',len(CUT))
for h,n in CUT.most_common(30): print(n,repr(h))
