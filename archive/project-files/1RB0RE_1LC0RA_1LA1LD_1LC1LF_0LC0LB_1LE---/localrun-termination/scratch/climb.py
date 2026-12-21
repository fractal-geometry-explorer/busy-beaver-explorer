import subprocess, random, sys
P=subprocess.Popen(['./lr'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def ev(tl):
    P.stdin.write(f"{len(tl)} {' '.join(map(str,tl))}\n"); P.stdin.flush()
    o,n,r,e=map(int,P.stdout.readline().split()); return o,n,r,e
rnd=random.Random(int(sys.argv[1])); obj=sys.argv[2]
def score(tl):
    o,n,r,e=ev(tl)
    if o in (3,4,5): return 10**9,(o,n,r,e)
    if obj=='reach': return r,(o,n,r,e)
    if obj=='ext': return (e if o==2 else -99),(o,n,r,e)
    if obj=='steps': return n/ (1+sum(tl)+len(tl))**1.5,(o,n,r,e)
best=None
for restart in range(int(sys.argv[3])):
    tl=[rnd.choice((1,2,1,2,0,3,4,5,6)) for _ in range(rnd.randint(3,30))]
    while tl and tl[-1]==0: tl.pop()
    s,info=score(tl)
    for it in range(3000):
        t2=list(tl); op=rnd.random(); i=rnd.randrange(len(t2)+1)
        if op<0.4 and t2: t2[min(i,len(t2)-1)]=rnd.choice((0,1,2,3,4,5,6,7,8))
        elif op<0.7: t2.insert(i,rnd.choice((0,1,2,3,4,5,6)))
        elif t2: del t2[min(i,len(t2)-1)]
        while t2 and t2[-1]==0: t2.pop()
        if not t2 or len(t2)>60: continue
        s2,i2=score(t2)
        if s2>=s: tl,s,info=t2,s2,i2
    if best is None or s>best[0]: best=(s,info,tl); print(best,flush=True)
