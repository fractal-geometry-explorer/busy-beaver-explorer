import sys,random
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/py')
import phasemap as P
rnd=random.Random(5); H=0; tot=0
for tr in range(400):
    w=bytes([1])+bytes(rnd.randint(0,1) for _ in range(rnd.randint(5,60)))
    K=10**30+rnd.randint(0,3); Z=1+4*rnd.randint(0,3)+ (2 if rnd.random()<0.5 else 0)
    try:
        for s in range(rnd.choice([50,300,2000])):
            w,K,Z,dt=P.full_sweep(w,K,Z); tot+=1
    except P.Halt as h:
        H+=1; print("HALT",Z%4,str(h)[:80])
print("halts",H,"sweeps",tot)
