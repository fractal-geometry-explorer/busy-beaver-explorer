import subprocess,sys,collections
from itertools import groupby
p=subprocess.Popen(['/tmp/wc/phase'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def phase(P,zs):
    p.stdin.write(f"{P} {zs}\n"); p.stdin.flush(); return p.stdout.readline().split()
maxlen=int(sys.argv[1]); start='1'*14
seen={start}; q=collections.deque([start])
while q:
    P=q.popleft()
    for res in (1,3):
        base=4*len(P)+40; zs=base+res-(base%4); r=phase(P,zs)
        if r[0]=='HALT': print('HALT'); continue
        if len(r[0])<=maxlen and r[0] not in seen: seen.add(r[0]); q.append(r[0])
ones=collections.Counter(); zeros=collections.Counter(); first=collections.Counter(); last=collections.Counter()
for P in seen:
    g=[(k,len(list(v))) for k,v in groupby(P)]
    first[g[0]]+=1; last[g[-1]]+=1
    for i,(k,n) in enumerate(g):
        if i==0: continue
        (ones if k=='1' else zeros)[n]+=1
print('first',first); print('last',sorted(last.items())); print('ones',sorted(ones.items())); print('zeros',sorted(zeros.items()))
