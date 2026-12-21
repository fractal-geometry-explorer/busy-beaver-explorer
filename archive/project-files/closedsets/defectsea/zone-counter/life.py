import collections,sys
alive={}  # r -> start turn
life=collections.Counter(); maxes=[]
best=0
for l in open(sys.argv[1]):
    p=l.split()
    if p[1]=='odd': continue
    t=int(p[0]); rs=set(map(int,p[2:]))
    for r in list(alive):
        if r not in rs:
            a=t-alive.pop(r); life[a]+=1
            if a>best: best=a; maxes.append((t,a,r))
    for r in rs:
        if r not in alive: alive[r]=t
tot=sum(life.values())
print('anchors',tot)
for a in sorted(life): print(a,life[a], '%.2e'%(sum(v for k,v in life.items() if k>=a)/tot))
print('records',maxes)
