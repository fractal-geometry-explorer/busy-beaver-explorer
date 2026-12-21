"""End of an S1 epoch E(n, S1) from the closed form of the counter (assumptions in NOTES): returns the next epoch
record of a reduced tape (a, c, d replaced by small values in the same class mod RED)."""
import sys, random, collections
import sc, odd, ctrlaw
from fam import name
RED=12
BASE=120
def state(n, margin=60):
    par=n&1
    L0=3*n+(9 if par else 0)
    # largest stable (w,V) with L0-used >= margin, used = 3N-5+2[V odd], N = 2^w+V
    N=(L0-margin+5)//3
    while 3*N-5+2*((N)&1)>L0-margin: N-=1
    w=N.bit_length()-1; V=N-(1<<w)
    t,dd,z,u=ctrlaw.stable(w,V,-4,-5,-2)
    if par: z=z[:-10]
    return par,w,V,t,dd,z,L0-u
def tape(n, da=0, dc=0, ddd=0, red=RED, margin=60):
    par,w,V,t,dd,z,L=state(n,margin)
    if par: a=2*n+4+t; d=2*n-1-dd; c=None
    else: a=2*n+2+t; c=2*n; d=2*n-2-dd
    a+=da; d+=ddd
    if red:
        a=sc.red(a,red); d=BASE+d%red
        if c is not None: c=BASE+(c+dc)%red
    pf="111" if par else "011111"
    mid="1"+"001"*d if par else "1"+"001"*c+"11100111"+"001"*d
    return "0"+pf+"00111"*a+mid+z+("001111"*(L//6+1))[:L]
def end(n, **kw):
    for r in odd.recs3(tape(n,**kw),5): return r
if __name__=="__main__":
    cmd=sys.argv[1]
    if cmd=="val":
        ref={}
        import glob
        for f in glob.glob(sc.HERE+'scan_?.txt'):
            for l in open(f):
                x=l.split(); ref[int(x[0])]=x[2]
        for fn in ('s1_100_611.txt','s1_612_2000.txt'):
            for l in open(sc.HERE+fn):
                x=l.split()
                if len(x)==5: ref[int(x[1])]=name(x[4])
        ns=sorted(ref); random.seed(1); pick=[n for n in ns if n<1100]+random.sample([n for n in ns if n>=1100],1500)
        bad=0
        for n in pick:
            r=end(n)
            if name(r[-1])!=ref[n]: bad+=1; print(n,r,ref[n]) if bad<10 else None
        print("checked",len(pick),"mismatch",bad)
    elif cmd=="sens":
        random.seed(2)
        for which in ("da","dc","ddd"):
            for delta in (1,2,3,4,6):
                diff=0; tot=0
                for n in random.sample(range(1000,40000),150):
                    tot+=1; diff+= end(n)[-1]!=end(n,**{which:delta})[-1]
                print(which,delta,"changed",diff,"of",tot,flush=True)
    elif cmd=="base":
        random.seed(7); lo,hi=int(float(sys.argv[2])),int(float(sys.argv[3])); diff=0; tot=int(sys.argv[4])
        g=globals()
        for i in range(tot):
            n=random.randrange(lo,hi)
            g["BASE"]=120; r1=end(n)[-1]; g["BASE"]=240; r2=end(n)[-1]; g["BASE"]=36; r3=end(n)[-1]
            diff+= r1!=r2
            if r1!=r2 or r1!=r3: print(n,name(r3),name(r1),name(r2),flush=True)
        print("base 120 vs 240 changed",diff,"of",tot)
    elif cmd=="rand":
        lo,hi,cnt,seed=int(float(sys.argv[2])),int(float(sys.argv[3])),int(sys.argv[4]),int(sys.argv[5])
        random.seed(seed); C=collections.Counter()
        for i in range(cnt):
            n=random.randrange(lo,hi); r=end(n)
            nm=name(r[-1]) if r[0]=="EPOCH" else r[0]; C[nm]+=1
            if nm not in ("S0","S3","S4","S5","S6","S7","F1(0)","F2(1)"): print("RARE",n,nm,flush=True)
        print("TALLY",lo,hi,dict(C),flush=True)
