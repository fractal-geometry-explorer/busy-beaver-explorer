import sys, random, collections; sys.path.insert(0,'.')
from group_macro import *
rnd=random.Random(int(sys.argv[1])); alpha=[(2,1),(2,3),(2,5),(3,4),(4,3),(2,2)]
mx=collections.Counter(); ex=[]
for t in range(int(sys.argv[2])):
    gs=[]
    for i in range(rnd.randint(1,8)):
        gs.append(rnd.choice(alpha)); gs+=[(2,2)]*rnd.randint(0,3)
    Y=[Blank()]
    for k in range(int(sys.argv[3])):
        r=core(gs)
        if r[0]=='ok': gs,Y,st=end_transition(r[1],Y)
        elif r[0]=='overflow': _,pre,g=r; gs,Y,st=overflow(pre,g,Y)
        else:
            _,P,rr=r; reading=gcells(list(reversed(rr[:2])))+[0,1]*P+[1,1,1]
            ng,Y,st=local(reading,4,Y,ctxleft=len(rr)>2); gs=ng+rr[2:]
        ys=ystr(Y)
        z=max((len(x) for x in ys.replace('_','').split('1')[1:-1]), default=0) if '1' in ys else 0
        mx[z]+=1
        if '11' in ys: mx['11']+=1
        if z>=4 and len(ex)<3: ex.append(ys[:60])
print(sorted(mx.items(),key=str)); print(ex)
