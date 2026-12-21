"""Shortcut for odd-size S1 epochs (counter eats the (001) run directly; no separator)."""
import sc, odd, sys, pickle, os
from fam import name
def harvest(Kh, D0=60):
    tape="0"+"011111"+"00111"*12+"1"+"001"*D0+"011111100"+("100111"*(Kh+1))[:6*Kh]
    out=[]
    for r in odd.recs3(tape,3):
        if len(r)==9 and r[2]==-1 and r[3]>=5 and r[5]>=60 and r[6] in sc.ROT: out.append(r)
        elif out: break
    a0,d0,L0=out[0][1],out[0][3],out[0][5]
    return [(r[1]-a0,d0-r[3],r[4],L0-r[5],r[6],r[7],r[8]) for r in out]
def end_odd(n,H,m,margin=60):
    assert n%2==1
    L0=3*n+9
    i=max(j for j in range(len(H)) if L0-H[j][3]>=margin)
    assert i<len(H)-1, "harvest too short"
    ao,dd,pre,used,f6,post,pf=H[i]
    a=2*n+3+ao; d=2*n-1-dd; L=L0-used
    if m: a,d=sc.red(a,m),sc.red(d,m)
    tape="0"+pf+"00111"*a+"1"+"001"*d+pre+(f6*(L//6+1))[:L]+post
    for r in odd.recs3(tape,5): return r
if __name__=="__main__":
    Kh=int(sys.argv[2]); pk=sc.HERE+'harvest_odd_%d.pkl'%Kh
    if os.path.exists(pk): H=pickle.load(open(pk,'rb'))
    else:
        H=harvest(Kh); pickle.dump(H,open(pk,'wb'))
    print(len(H),H[0],H[-1][3],flush=True)
    if sys.argv[1]=="val":
        real={}
        for fn in ('s1_100_611.txt','s1_612_2000.txt'):
            for l in open(sc.HERE+fn):
                f=l.split()
                if len(f)==5: real[int(f[1])]=f[4]
        bad=tot=0
        for n in sorted(real):
            if n%2==0 or n>int(sys.argv[3]): continue
            r=end_odd(n,H,int(sys.argv[4])); tot+=1
            if r[-1]!=real[n]: bad+=1; print(n,r,real[n])
        print("mismatches",bad,"of",tot)
    else:
        n0,n1,part,nparts=map(int,sys.argv[3:7])
        for n in range(n0|1,n1,2):
            if (n//2)%nparts!=part: continue
            r=end_odd(n,H,12)
            print(n, r[0], name(r[-1]) if r[0]=="EPOCH" else "", r[2] if r[0]=="EPOCH" else "", flush=True)
