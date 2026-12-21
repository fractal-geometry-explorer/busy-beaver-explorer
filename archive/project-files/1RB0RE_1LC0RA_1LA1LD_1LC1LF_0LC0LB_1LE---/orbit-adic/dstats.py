"""Orbit statistics of phiG (block model tm.step) by base-3 divide and conquer, with visit counts per (r, tail),
excursion lengths (phases between visits to the empty tail) and residue-pair counts."""
import sys, json, time, collections
import gmpy2
from gmpy2 import mpz
from tm import step
sys.setrecursionlimit(10000)
ORB={"9":(9,()),"11_6":(11,(6,)),"15":(15,()),"5":(5,())}
TAB={}
VIS=collections.Counter()
EXC=collections.Counter()
st={"cur":0,"maxexc":0,"maxexc_at":0,"maxcells":0}
def entry(r,T):
    e=TAB.get((r,T))
    if e is None:
        base=3*(40+3*sum(T)+3*len(T))+r
        s=step(base,T)
        if s=='H': e=('H',)
        else: e=(3*s[0]-8*base, s[1])
        TAB[(r,T)]=e
    return e
def compose(Ml,T,n,idx):
    if n<=48:
        C=mpz(0);p3=mpz(1);M=Ml
        for i in range(n):
            r=int(M%3)
            e=entry(r,T)
            if e[0]=='H': raise SystemExit(f"HALT at phase {idx+i} r={r} T={T}")
            VIS[(r,T)]+=1
            c,T2=e
            C=8*C+c*p3; p3*=3; M=(8*M+c)//3
            if T2==():
                EXC[st["cur"]+1]+=1
                if st["cur"]+1>st["maxexc"]: st["maxexc"]=st["cur"]+1; st["maxexc_at"]=idx+i+1
                st["cur"]=0
            else: st["cur"]+=1
            T=T2
        return C,T
    h=n//2
    C1,T1=compose(Ml%(mpz(3)**h),T,h,idx)
    p3h=mpz(3)**h
    Mh=(mpz(8)**h*Ml+C1)//p3h
    C2,T2=compose(Mh%(mpz(3)**(n-h)),T1,n-h,idx+h)
    return mpz(8)**(n-h)*C1+p3h*C2,T2
def main():
    o=sys.argv[1]; tot=int(float(sys.argv[2])); blk=1<<20
    M,T=ORB[o]; M=mpz(M); ph=0; t0=time.time()
    while ph<tot:
        n=min(blk,tot-ph)
        C,T2=compose(M%(mpz(3)**n),T,n,ph)
        M=(mpz(8)**n*M+C)//(mpz(3)**n); T=T2; ph+=n
    out={"orbit":o,"phases":ph,"bits":int(M.bit_length()),"T":list(T),"secs":time.time()-t0,
         "vis":[[r,list(t),v] for (r,t),v in VIS.items()],"exc":sorted(EXC.items()),"st":st}
    json.dump(out,open(f"stats_{o}.json","w"))
    print(o,ph,out["bits"],T,out["secs"])
main()
