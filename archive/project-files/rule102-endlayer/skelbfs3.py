"""Abstract BFS on skeletons: a run of odd regular groups keeps its first and last group (sizes <= K exact, else
mod 4 class), its middle becomes 'R' (>= 1 arbitrary odd groups).  Even regular groups: size <= K exact, else mod 4."""
import sys, random, collections, pickle, os
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, split, END, regular
LIM=int(sys.argv[1]); S=int(sys.argv[2]); MI=int(sys.argv[3]); K=int(sys.argv[4])
M = FastModel(MACHINES[MI])
rng = random.Random(1)
def ab(x):
    m,s=x
    if s==3 and m>K: return ('O' if m%2 else 'E')+str(m%4)
    return x
def sk(t):
    out=[]; i=0; n=len(t)
    while i<n:
        if regular(t[i]):
            j=i
            while j<n and regular(t[j]): j+=1
            L=j-i
            if L==1: out.append(ab(t[i]))
            elif L==2: out += [ab(t[i]), ab(t[i+1])]
            else: out += [ab(t[i]), 'R', ab(t[j-1])]
            i=j
        else: out.append(ab(t[i])); i+=1
    return tuple(out)
def conc(w):
    out=[]
    for a in w:
        if a=='R': out += [(rng.choice([1,1,1,3,3,5,7,9,11]),3) for _ in range(rng.choice([1,1,2,2,3,4,5]))]
        elif isinstance(a,str):
            r=int(a[1]); v=K+1
            while v%4!=r: v+=1
            out.append((v+4*rng.choice([0,0,1,2,3,7]),3))
        else: out.append(a)
    return tuple(out)
start=sk(((2,END),))
seen={start:0}; par={start:None}; q=collections.deque([start]); halts=[]; bad=collections.Counter()
while q and len(seen)<LIM:
    w=q.popleft()
    for _ in range(S):
        t=conc(w); U=M.G(t)
        if isinstance(U,str):
            if U=='HALT':
                halts.append(fmt(t))
                if len(halts)<=2:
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
ln=collections.Counter(len(w) for w in seen); print(sorted(ln.items()))
pickle.dump(seen,open(f'skel3_m{MI}_K{K}.pkl','wb'))
