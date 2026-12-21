import collections
seqs=collections.OrderedDict()
for line in open('a2e10.txt'):
    f=line.split()
    if f[0]=='HALT': continue
    s,wp,n,m,B=map(int,f[:5])
    seqs.setdefault(wp-2*n,[]).append((s,wp,n,m,B,f[5]))
walls=[(k,v) for k,v in seqs.items() if not (len(v)==1 and v[0][2]==0)]
out=[]
for k,v in walls:
    s,wp,n,m,B,t=v[0]
    enc=[(k2,v2) for k2,v2 in walls if k2<k and v2[0][0]<s and v2[-1][0]>s]
    if not enc: continue
    k2,v2=max(enc)
    prev=[a for a in v2 if a[0]<s][-1]
    out.append((prev[0],prev[1]-10,wp+2*(m+B)+400,s,wp,n,m,B,prev[2:5]))
out.sort()
with open('trip.txt','w') as f:
    for o in out: f.write(' '.join(map(str,o[:3]))+'\n')
with open('trip_meta.txt','w') as f:
    for o in out: f.write(repr(o)+'\n')
print(len(out)); print(out[:3])
