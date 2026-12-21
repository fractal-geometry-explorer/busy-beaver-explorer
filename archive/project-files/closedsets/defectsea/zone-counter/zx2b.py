import sys
sys.argv=['x','x','none']
exec(open('zx2.py').read())
import collections
rows=[l.split()[2] for l in open('raw.txt')]
start=split(rows[200]); seen={start:None}; Q=collections.deque([start]); ev=collections.Counter(); dj=0
while Q and len(seen)<int(__import__('os').environ['LIM']):
    s=Q.popleft()
    for m in (0,1):
        r=step(s[0],s[1],m)
        if len(r)<2: ev[r[0]]+=1; continue
        if r not in seen:
            seen[r]=s; Q.append(r)
            if r[0].count('11')>=2: dj+=1
print(len(seen),len(Q),ev,'double-junction states',dj, 'max zone',max(len(s[0]) for s in seen))
