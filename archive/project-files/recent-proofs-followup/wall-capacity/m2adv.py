import subprocess,sys,collections
from itertools import groupby
p=subprocess.Popen(['/tmp/wc/phase'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def phase(P,zs):
    p.stdin.write(f"{P} {zs}\n"); p.stdin.flush(); return p.stdout.readline().split()
def zmap(z):
    k,r=divmod(z,4); return 6*k+1 if r==1 else 6*k+7
def rle(P): return ' '.join(f"{k}^{len(list(g))}" for k,g in groupby(P))
maxlen=int(sys.argv[1])
start='1'*14
par={start:None}; q=collections.deque([start]); halts=[]; bon=collections.Counter(); lg=collections.Counter()
while q:
    P=q.popleft()
    for res in (1,3):
        base=4*len(P)+40; zs=base+res-(base%4)
        r=phase(P,zs)
        if r[0]=='HALT': halts.append((P,res)); continue
        P2=r[0]; c=int(r[1])-zmap(zs); bon[c]+=1; lg[int(r[2])]+=1
        if len(P2)>maxlen or P2 in par: continue
        par[P2]=(P,res); q.append(P2)
print(len(par),'prefixes; halts',len(halts),'bonuses',dict(bon),'left growth',dict(lg))
for P,res in halts[:3]:
    ch=[res]; x=P
    while par[x] is not None: x,rr=par[x]; ch.append(rr)
    print('HALT from',rle(P),'res',res,'residue seq from start (latest first)',ch)
