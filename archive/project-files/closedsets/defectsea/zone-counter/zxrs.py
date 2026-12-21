import os
import sys,os
R=int(sys.argv[1]); LIM=int(sys.argv[2])
sys.argv=['x','x','none']
exec(open('zx2s.py').read())
import collections
rows=[l.split()[2] for l in open(os.environ.get('RAW','raw.txt'))]
start=split(rows[200])+(0,)
seen={start:None}; Q=collections.deque([start]); ev=collections.Counter()
while Q and len(seen)<LIM:
    s=Q.popleft()
    for m in (0,1):
        run=s[2]+1 if m==1 else 0
        if run>R: continue
        r=step(s[0],s[1],m)
        if len(r)<2: ev[r[0]]+=1; continue
        r=r+(run,)
        if r not in seen: seen[r]=s; Q.append(r)
print('R',R,'states',len(seen),'open',len(Q),ev,'maxzone',max(len(x[0]) for x in seen))
