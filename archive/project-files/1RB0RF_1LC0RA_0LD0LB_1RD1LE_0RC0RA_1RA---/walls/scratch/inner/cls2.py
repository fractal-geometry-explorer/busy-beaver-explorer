import collections
seqs=collections.OrderedDict()
for line in open('a2e10.txt'):
    f=line.split()
    if f[0]=='HALT': continue
    s,wp,n,m,B=map(int,f[:5])
    seqs.setdefault(wp-2*n,[]).append((s,wp,n,m,B,f[5]))
walls=[(k,v) for k,v in seqs.items() if not (len(v)==1 and v[0][2]==0)]
c=collections.Counter(); ex=collections.defaultdict(list)
for k,v in walls:
    s,wp,n,m,B,t=v[0]
    enc=[(k2,v2) for k2,v2 in walls if k2<k and v2[0][0]<s and v2[-1][0]>s]
    inner=bool(enc)
    shape='big' if (m>=4 and B>=12) else f'small'
    c[(inner,shape,t[-4:])]+=1; ex[(inner,shape,t[-4:])].append((s,n,m,B,len(v),[ (e[1][-1][2],e[1][-1][3],e[1][-1][4]) for e in enc][-1:]))
for x,y in c.items(): print(y,x, ex[x][:6])
