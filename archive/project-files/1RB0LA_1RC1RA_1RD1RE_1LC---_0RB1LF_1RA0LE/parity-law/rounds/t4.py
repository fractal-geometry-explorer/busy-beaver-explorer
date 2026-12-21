from inv import *
import random,sys
def parse(tape,h):
    ks=sorted(p for p,b in tape.items() if b); lo=ks[0]; hi=ks[-1]
    left=rle([tape.get(i,0) for i in range(lo,h)])
    g=0;i=h
    while i<=hi and tape.get(i,0)==0: g+=1;i+=1
    R=rle([tape.get(j,0) for j in range(i,hi+1)])
    return left,g,R
def check(tape,h,cfg):
    if tape.get(h,0)!=0: return 'headcell'
    left,g,R=parse(tape,h)
    if not left or left[-1][0]!=1: return 'leftadj'
    blocks=[l for b,l in left if b==1]
    for b,l in left:
        if b==0 and l>1: return 'leftgap'
    for x in blocks[:-1]:
        if x%2: return 'leftodd'
    if not R: return None
    if not cfg['gok'](g,blocks[-1]): return 'g%d_b%d'%(g%4,blocks[-1]%4)
    for b,l in R:
        if b==0 and l>1 and l%2: return 'Rgap'
        if b==1 and l>2: return 'R1run'
    return None
def gen(cfg):
    nl=random.randint(1,6)
    blocks=[random.choice(cfg['bchoices']) for _ in range(nl-1)]+[random.randint(3,12)]
    while True:
        g=random.randint(1,30)
        if cfg['gok'](g,blocks[-1]): break
    tape={};p=0
    for i,b in enumerate(blocks):
        for _ in range(b): tape[p]=1;p+=1
        if i<nl-1: tape[p]=0;p+=1
    h=p; p+=g
    for _ in range(random.randint(1,8)):
        o=random.choice(cfg['ones'])
        for _ in range(o): tape[p]=1;p+=1
        p+=random.choice(cfg['zs'])
    return tape,h
cfgs={
 'A': dict(bchoices=[2,4,6,8,10,14,22], gok=lambda g,b: g%2==1, ones=[1,1,1,2], zs=[1,1,1,2,2,4,6,10]),
 'B': dict(bchoices=[2,6,10,14,22], gok=lambda g,b: g%4==3, ones=[1,1,1,2], zs=[1,1,1,2,2,6,10]),
 'C': dict(bchoices=[2,6,10,14,22], gok=lambda g,b: g%4==3, ones=[1], zs=[1,1,1,2,2,6,10]),
}
cfgs['D']=dict(bchoices=[2,6,10,14,22], gok=lambda g,b: g%2==1, ones=[1], zs=[1,1,1,2,2,6,10])
cfgs['E']=dict(bchoices=[2,4,6,8,10,14,22], gok=lambda g,b: g%2==1, ones=[1], zs=[1,1,1,2,2,4,6,10])
cfgs['F']=dict(bchoices=[2,6,10,14,22], gok=lambda g,b: g%2==1, ones=[1], zs=[1,1,1,2,2,4,6,10])
cfgs['G']=dict(bchoices=[2,4,6,8,10,14,22], gok=lambda g,b: g%2==1 and (b%2==0 or g>=3), ones=[1], zs=[1,1,1,2,2,4,6,10])
cfgs['H']=dict(bchoices=[2,4,6,8,10,14,22], gok=lambda g,b: g%2==1 and (b%2==0 or g>=3), ones=[1,1,1,2], zs=[1,1,1,2,2,4,6,10])
cfg=cfgs[sys.argv[2]]
random.seed(int(sys.argv[1]))
bad={}
for trial in range(int(sys.argv[3]) if len(sys.argv)>3 else 20000):
    tape,h=gen(cfg)
    orig=dict(tape)
    res,tape,h2,k=run(tape,h)
    if res=='lim': continue
    why='HALT' if res=='halt' else check(tape,h2,cfg)
    if why:
        if why not in bad:
            bad[why]=0
            ks=sorted(orig); s=''.join(str(orig.get(i,0)) for i in range(ks[0],max(ks)+1))
            print(why,'from', s[:h-ks[0]],'|',s[h-ks[0]:],'steps',k)
        bad[why]+=1
print(bad)
