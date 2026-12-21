from inv import *
import random,sys
def check(tape,h,gmod=None):
    a,hi_=runs(tape,h)
    if tape.get(h,0)!=0: return 'headcell'
    # left
    ks=sorted(p for p,b in tape.items() if b)
    lo=ks[0]; hi=ks[-1]
    if tape.get(h-1,0)!=1: return 'leftadj'
    z=0
    for i in range(lo,h):
        if tape.get(i,0)==0: z+=1
        else:
            if z>1: return 'leftgap%d'%z
            z=0
    g=0;i=h
    while i<=hi and tape.get(i,0)==0: g+=1;i+=1
    if i>hi: g=None
    if gmod and g is not None and g%4 not in gmod: return 'g%d'%g
    R=rle([tape.get(j,0) for j in range(i,hi+1)])
    for b,l in R:
        if b==0 and l>1 and l%2: return 'Rgap%d'%l
        if b==1 and l>2: return 'R1run%d'%l
    return None
def gen(nl,nr,g):
    tape={};p=0
    blocks=[random.choice([1,2,3,4,5,6,7,8,9,10,11,14,22]) for _ in range(nl)]
    blocks[-1]=max(blocks[-1],3)
    for i,b in enumerate(blocks):
        for _ in range(b): tape[p]=1;p+=1
        if i<nl-1: tape[p]=0;p+=1
    h=p; p+=g
    first=True
    for _ in range(nr):
        o=random.choice([1,1,1,2]) 
        for _ in range(o): tape[p]=1;p+=1
        z=random.choice([1,1,1,2,2,4,6,10])
        p+=z
    return tape,h
random.seed(int(sys.argv[1]))
gm=set(map(int,sys.argv[2].split(','))) if len(sys.argv)>2 else None
bad={}
for trial in range(20000):
    g=random.choice([x for x in range(1,40) if gm is None or x%4 in gm])
    tape,h=gen(random.randint(1,6),random.randint(0,8),g)
    orig=dict(tape)
    res,tape,h2,k=run(tape,h)
    if res=='lim': continue
    if res=='halt': why='HALT'
    else: why=check(tape,h2,gm)
    if why:
        key=why
        if key not in bad:
            bad[key]=1
            ks=sorted(orig); 
            s=''.join(str(orig.get(i,0)) for i in range(ks[0],max(ks)+1))
            print(why,'from', s[:h-ks[0]],'|',s[h-ks[0]:],'steps',k)
        else: bad[key]+=1
print(bad)
