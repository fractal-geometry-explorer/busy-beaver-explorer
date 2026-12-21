import sys,random,collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/py')
import zonemap as Z, stackmodel as S
tow=lambda s: tuple(int(c) for c in reversed(s))
random.seed(int(sys.argv[2])); c=collections.Counter(); ex=[]
for t in range(int(sys.argv[1])):
    L=random.randint(1,5)
    lv=[(random.randint(0,int(sys.argv[3])),random.random()<0.4) for _ in range(L)]
    W=tow(S.word(lv)); hist=[]
    for st in range(int(sys.argv[4])):
        p=random.randint(0,1); hist.append(p)
        if len(W)>400: c['big']+=1; break
        r=Z.step_map(W,10**7+p)
        if len(r)==1:
            c[r[0]]+=1; ex.append((r[0],lv,hist,Z.show(W))); break
        W=r[0]
    else: c['survive']+=1
print(c)
for e in ex[:10]: print(e)
