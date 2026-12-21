"""Abstract BFS on skeletons: runs of odd regular groups -> 'R', even regular groups -> 'E', other tokens exact."""
import sys, random, collections, pickle
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, split, END, regular
MI=int(sys.argv[3]) if len(sys.argv)>3 else 0
M = FastModel(MACHINES[MI])
rng = random.Random(1)
COMMON={(3,0),(3,2),(1,END),(2,END)}
def sk(t):
    out=[]
    for i,x in enumerate(t):
        m,s=x
        if regular(x) and i+1<len(t) and not regular(t[i+1]) and not (t[i+1][1]==3) and t[i+1] not in COMMON:
            out.append(x)
        elif regular(x):
            if not out or out[-1]!='R': out.append('R')
        elif s==3 and m%2==0: out.append('E')
        else: out.append(x)
    return tuple(out)
def conc(w):
    out=[]
    for a in w:
        if a=='R': out += [(rng.choice([1,1,1,3,3,5,7,9,11]),3) for _ in range(rng.choice([1,1,2,2,3,4,5]))]
        elif a=='E': out.append((rng.choice([2,2,4,4,6,8,10,12,14]),3))
        else: out.append(a)
    return tuple(out)
LIM=int(sys.argv[1]); S=int(sys.argv[2])
start=sk(((2,END),))
seen={start:0}; par={start:None}; q=collections.deque([start]); halts=[]; bad=collections.Counter()
while q and len(seen)<LIM:
    w=q.popleft()
    for _ in range(S):
        t=conc(w); U=M.G(t)
        if isinstance(U,str):
            if U=='HALT':
                halts.append(fmt(t))
                if len(halts)<=3:
                    print('HALT',fmt(t)); x=w
                    while x is not None: print('   <-', x, par[x][1] if par[x] else ''); x=par[x][0] if par[x] else None
                    sys.stdout.flush()
            else: bad[U]+=1
            continue
        for y in (0,1):
            n=sk(split(U,y))
            if n not in seen: seen[n]=seen[w]+1; q.append(n); par[n]=(w, fmt(t)+' -> '+fmt(U)+' y='+str(y))
print('skeletons',len(seen),'queue',len(q),'halts',len(halts),dict(bad))
byd=collections.Counter(seen.values()); print(sorted(byd.items()))
toks=collections.Counter(a for w in seen for a in w if a not in ('R','E')); print(toks)
ln=collections.Counter(len(w) for w in seen); print(sorted(ln.items()))
pickle.dump(seen,open(f'skel_m{MI}.pkl','wb'))
