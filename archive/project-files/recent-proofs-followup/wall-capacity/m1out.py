import sys,collections,itertools,re
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/py')
import zonemap as Z, stackmodel as S
tow=lambda s: tuple(int(c) for c in reversed(s))
maxlen=int(sys.argv[1]); kmax=int(sys.argv[2])
starts=set()
for L in range(1,4):
    for ks in itertools.product(range(kmax+1),repeat=L):
        for ps in itertools.product([False,True],repeat=L):
            starts.add(tow(S.word(list(zip(ks,ps)))))
par={w:None for w in starts}; q=collections.deque(starts); outs=[]
while q:
    W=q.popleft()
    for p in (0,1):
        r=Z.step_map(W,10**7+p)
        if len(r)==1: print('!!',r,Z.show(W),p); continue
        W2=r[0]
        if len(W2)>maxlen or W2 in par: continue
        par[W2]=(W,p); q.append(W2)
        if S.unword(Z.show(W2)) is None: outs.append((W2,W,p))
def tok(s):
    # tokenise b=110 runs
    return re.sub(r'(110)+', lambda m:'b^%d '%(len(m.group(0))//3), s)
outs.sort(key=lambda t:len(t[0]))
for W2,W,p in outs[:40]:
    print(tok(Z.show(W2)),'   <=',tok(Z.show(W)),'par',p, S.unword(Z.show(W)))
