import sys,random
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/py')
import phasemap as P
rnd=random.Random(9); bad=0; n=0
for tr in range(3000):
    w=bytes([1])+bytes(rnd.randint(0,1) for _ in range(rnd.randint(2,30)))+bytes([0])
    for T in (12,16,24,40):
        K=T+rnd.randint(0,3); Z=T+rnd.randint(0,3)
        outs=[]
        for s in (0,4,8,16):
          for u in (0,4,8):
            try: r=P.raw_sweep(w,K+s,Z+u,64)
            except P.Halt: r=('H',)
            if r is None: r=('L',)
            outs.append((r[1] if len(r)>1 else r[0], r[2]-s if len(r)>2 else None, r[3]-u if len(r)>3 else None) if r[0] not in ('H','L') else r)
        n+=1
        if len(set(map(str,outs)))>1:
            bad+=1
            if bad<=3: print("T",T,"K",K,"Z",Z,"w",w.hex(), set(map(str,outs)))
print("checked",n,"non-uniform",bad)
