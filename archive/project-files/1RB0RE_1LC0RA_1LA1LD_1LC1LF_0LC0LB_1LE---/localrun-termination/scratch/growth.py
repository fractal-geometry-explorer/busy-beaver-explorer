import random, subprocess
p=subprocess.Popen(['./lr2'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def run(tl):
    p.stdin.write(f"{len(tl)} "+" ".join(map(str,tl))+"\n"); p.stdin.flush()
    o=p.stdout.readline().split(); return int(o[0]),int(o[1])
random.seed(1)
for nb in (5,10,20,40,80,160):
    best=0;bt=None
    for r in range(3):
        tl=[random.randint(0,4) for _ in range(nb)]
        o,s=run(tl)
        for it in range(3000):
            t2=tl[:]; i=random.randrange(nb); t2[i]=random.randint(0,6)
            o2,s2=run(t2)
            if o2 in (1,2) and s2>=s: tl,s=t2,s2
        if s>best: best,bt=s,tl
    cells=sum(bt)+len(bt)
    print(nb,cells,best,run(bt),bt,flush=True)
