import sys,random
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/py')
import phasemap as P
rnd=random.Random(11); bad=0; n=0
for tr in range(4000):
    w=bytes([1])+bytes(rnd.randint(0,1) for _ in range(rnd.randint(2,30)))+bytes([0])
    K=rnd.randint(0,11); Z=12+rnd.randint(0,3)
    outs=[]
    for u in (0,4,8,16):
        try: r=P.raw_sweep(w,K,Z+u,64)
        except P.Halt: r=('H',)
        if r is None: outs.append('L'); continue
        if r[0]=='H': outs.append('H'); continue
        lo,v,K2,Z2,i=r
        ch=Z2<Z+u
        outs.append((ch,v, K2-u if ch else K2, Z2 if ch else Z2-u))
    n+=1
    if len(set(map(str,outs)))>1:
        bad+=1
        if bad<=3: print(K,Z,w.hex(),outs)
print("checked",n,"non-uniform",bad)
