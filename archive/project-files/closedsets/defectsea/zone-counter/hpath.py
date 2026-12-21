import sys
sys.argv=['x','x','none']
exec(open('zx2.py').read())
import collections,pickle
rows=[l.split()[2] for l in open('raw.txt')]
start=split(rows[200]); seen={start:None}; Q=collections.deque([start]); found=None
while Q and not found:
    s=Q.popleft()
    for m in (0,1):
        r=step(s[0],s[1],m)
        if len(r)<2:
            if r[0]=='HALT': found=(s,m); break
            continue
        if r not in seen: seen[r]=(s,m); Q.append(r)
s,m=found; bits=[m]; path=[s]
while seen[s] is not None: s,mm=seen[s]; bits.append(mm); path.append(s)
bits=bits[::-1]; path=path[::-1]
print('length',len(bits),'bits',''.join(map(str,bits)))
for x in path[-6:]: print(x[1],len(x[0]),x[0][:140])
pickle.dump((start,bits,path),open('hpath.pkl','wb'))
