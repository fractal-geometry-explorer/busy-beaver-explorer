import sys,random,collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/py')
import zonemap as Z, stackmodel as S
tow=lambda s: tuple(int(c) for c in reversed(s))
maxlen=int(sys.argv[1]); kmax=int(sys.argv[2])
import itertools
starts=set()
for L in range(1,int(sys.argv[3])+1):
    for ks in itertools.product(range(kmax+1),repeat=L):
        for ps in itertools.product([False,True],repeat=L):
            starts.add(tow(S.word(list(zip(ks,ps)))))
starts.add((1,))
par={w:None for w in starts}; q=collections.deque(starts); halts=[]; stuck=[]; out=0
while q:
    W=q.popleft()
    for p in (0,1):
        r=Z.step_map(W,10**7+p)
        if len(r)==1:
            (halts if r[0]=='halt' else stuck).append((W,p)); continue
        W2=r[0]
        if len(W2)>maxlen or W2 in par: continue
        par[W2]=(W,p); q.append(W2)
        if S.unword(Z.show(W2)) is None: out+=1
print(len(starts),'starts',len(par),'walls',out,'outside grammar; halts',len(halts),'stuck',len(stuck))
for W,p in halts[:5]:
    chain=[(Z.show(W),p)]; x=W
    while par[x] is not None: x,pp=par[x]; chain.append((Z.show(x),pp))
    print('HALT chain (latest first):',chain)
