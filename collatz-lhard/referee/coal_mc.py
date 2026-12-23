# Independent Monte Carlo for the two coalescence estimates exactly as stated in Lean.
# (1)  Coalescence: P(not Meets t x c) <= C0*sqrt((1+ln(2+c))/(t+1)),  x uniform mod 2^(t+1)
# (U)  CoalescenceU: P(not MeetU n p z h) <= C*(1+p+sqrt(ln(2+|z|)))/sqrt(n),  h uniform mod 2^n
import random, math, sys
def notmeet(X,Y,p,t):
    # meet: exists s<=t with X_s==Y_s and un_X = p + un_Y
    d=-p  # un_X - p - un_Y
    if X==Y and d==0: return 0
    for s in range(t):
        px=X&1; py=Y&1
        X=(3*X+1)>>1 if px else X>>1
        Y=(3*Y+1)>>1 if py else Y>>1
        d+=px-py
        if d==0 and X==Y: return 0
    return 1
def lnabs(z): 
    z=abs(z); return math.log(2+z) if z<1<<900 else z.bit_length()*math.log(2)
rng=random.Random(20261223)
runs=int(sys.argv[1]) if len(sys.argv)>1 else 800
TS=(1000,4000,16000) if len(sys.argv)<3 else tuple(int(v) for v in sys.argv[2].split(','))
print("estimate (1): ratio = P*sqrt(t+1)/sqrt(1+ln(2+c))")
for t in TS:
    for name,c in [("1",1),("3",3),("2^64",1<<64),("3^126-1",3**126-1),("2^(t/8)",1<<(t//8)),("2^(t/2)+1",(1<<(t//2))+1)]:
        r=runs if t<16000 else runs//4
        k=sum(notmeet(x,x+c,0,t) for x in (rng.getrandbits(t+1) for _ in range(r)))
        P=k/r; print(t,name,"P=%.3f ratio=%.2f +-%.2f"%(P,P*math.sqrt(t+1)/math.sqrt(1+lnabs(c)),math.sqrt(P*(1-P)/r)*math.sqrt(t+1)/math.sqrt(1+lnabs(c))),flush=True)
print("estimate (U): ratio = P*sqrt(n)/(1+p+sqrt(ln(2+|z|)))")
for n in (1000,4000):
    for p,name,z in [(0,"1",1),(1,"0",0),(1,"-1",-1),(3,"1",1),(10,"7",7),(3,"2^200",1<<200),(40,"1",1)]:
        k=sum(notmeet(h,3**p*h+z,p,n) for h in (rng.getrandbits(n) for _ in range(runs)))
        P=k/runs; print(n,"p=%d z=%s"%(p,name),"P=%.3f ratio=%.2f"%(P,P*math.sqrt(n)/(1+p+math.sqrt(lnabs(z)))),flush=True)
