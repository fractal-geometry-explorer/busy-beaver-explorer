import sys,random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/py')
import zonemap as Z, stackmodel as S
tow=lambda s: tuple(int(c) for c in reversed(s))
random.seed(int(sys.argv[2]))
res={}
for t in range(int(sys.argv[1])):
    L=random.randint(1,4)
    lv=[(random.randint(0,12),random.random()<0.4) for _ in range(L)]
    for p in (0,1):
        N=10**6+p
        r=Z.step_map(tow(S.word(lv)),N)
        m=S.stepN(lv,N)
        if len(r)!=2:
            key=(r[0],m is None)
            res.setdefault(key,[]).append((lv,p))
        else:
            ok = S.unword(Z.show(r[0])) is not None
            key=('ok', 'ingrammar' if ok else 'OUT', m is None)
            res.setdefault(key,[]).append((lv,p))
for k,v in res.items(): print(k,len(v),v[:4])
