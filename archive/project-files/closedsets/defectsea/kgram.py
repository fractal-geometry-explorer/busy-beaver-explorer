import collections,random,sys,subprocess
R=[]
for l in open('/tmp/dca/r1.txt'):
    p=l.split(); s=p[4]
    if len(s)%2==0 and all(s[k:k+2] in('10','00') for k in range(0,len(s),2)): R.append(p)
strs=[''.join('1' if p[4][k:k+2]=='00' else '0' for k in range(0,len(p[4]),2)) for p in R]
for k in range(2,13):
    g=set()
    for s in strs[100:]:
        s=s[4:-8]
        for i in range(len(s)-k+1): g.add(s[i:i+k])
    print(k,len(g),2**k)
g2=set()
for s in strs[100:]:
    s=s[4:-8]
    for i in range(len(s)-1): g2.add(s[i:i+2])
print('2grams',g2)
g=collections.Counter()
for s in strs[100:]:
    s=s[4:-8]
    for i in range(len(s)-5): g[s[i:i+6]]+=1
print(g)
gaps=collections.Counter()
for s in strs[100:]:
    s=s[4:-8]; idx=[i for i,c in enumerate(s) if c=='1']
    for a,b in zip(idx,idx[1:]): gaps[b-a]+=1
print(sorted(gaps.items())[:40])
print('mod3', collections.Counter(g%3 for g in gaps.elements()))
where=collections.Counter()
for s in strs[100:]:
    full=s; idx=[i for i,c in enumerate(full) if c=='1']
    for a,b in zip(idx,idx[1:]):
        if (b-a)%3: where[(a, len(full)-b)]+=1
print(sorted(where.items(), key=lambda x:-x[1])[:15])
# phases: all defects except first few - residues
ph=collections.Counter()
for s in strs[100:]:
    idx=[i for i,c in enumerate(s) if c=='1']
    ph[tuple(sorted(set((i-len(s))%3 for i in idx[1:-2])))]+=1
print(ph)
print('---phase2 positions')
cnt=collections.Counter()
for s in strs[100:]:
    idx=[i for i,c in enumerate(s) if c=='1']
    for j,i in enumerate(idx[:-2]):
        r=(i-len(s))%3
        if r!=0: cnt[(j, i, r)]+=1
print(sorted(cnt.items(), key=lambda x:-x[1])[:20])
