import sys,re,collections
rx=re.compile(r"(\S+) ([LR]) (\w) M=(\d*) E=(\d*) D1=(\d*) -> (\w) M'=(\d*) F=(\d*) D0=(\d*)")
rules=collections.defaultdict(list)
for line in open(sys.argv[1]):
    m=rx.match(line); 
    if not m: continue
    tm,side,q,M,E,D1,q2,M2,F,D0=m.groups()
    rules[tm].append((side,q,M,E,D1,q2,M2,F,D0))
out=collections.Counter()
res={}
for tm,rs in rules.items():
    L=[r for r in rs if r[0]=='L']; R=[r for r in rs if r[0]=='R']
    idx=collections.defaultdict(list)
    for r in R: idx[(r[1],r[2])].append(r)
    pairs=[]
    for l in L:
        for r in idx.get((l[5],l[6]),[]):
            if r[5]==l[1] and r[6]==l[2]:
                pairs.append((l,r))
    if pairs: res[tm]=pairs
print(len(res),"machines with a left+right carry pair (two-counter bouncer signature)")
for tm,p in sorted(res.items(), key=lambda x:len(x[1])):
    l,r=min(p,key=lambda x:len(x[0][4])+len(x[1][4])+len(x[0][2]))
    print(tm,len(p),"| L",l[1:],"| R",r[1:])
