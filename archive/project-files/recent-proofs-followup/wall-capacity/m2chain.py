import subprocess,sys,collections
from itertools import groupby
p=subprocess.Popen(['/tmp/wc/phase'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def phase(P,zs):
    p.stdin.write(f"{P} {zs}\n"); p.stdin.flush(); return p.stdout.readline().split()
def zmap(z):
    k,r=divmod(z,4); return 6*k+1 if r==1 else 6*k+7
def rle(P): return ' '.join(f"{k}^{len(list(g))}" for k,g in groupby(P))
maxlen=int(sys.argv[1]); start='1'*14
par={start:None}; q=collections.deque([start]); halts=[]
while q and not halts:
    P=q.popleft()
    for res in (1,3):
        base=4*len(P)+40; zs=base+res-(base%4); r=phase(P,zs)
        if r[0]=='HALT': halts.append((P,res)); break
        P2=r[0]
        if len(P2)<=maxlen and P2 not in par: par[P2]=(P,res,int(r[1])-zmap(zs)); q.append(P2)
P,res=halts[0]
ch=[(P,res,None)]; x=P
while par[x] is not None: x,rr,c=par[x]; ch.append((x,rr,c))
ch.reverse()
for i,(P,r,c) in enumerate(ch): print(i,r,rle(P))
print('residues',[r for _,r,_ in ch])
