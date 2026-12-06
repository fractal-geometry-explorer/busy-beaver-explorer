import sys, subprocess, collections, os
from fractions import Fraction as F
D0=int(os.environ.get('D0',6)); N=int(os.environ.get('N',3000))
def seq(m, steps=2*10**9):
    p='out0/%s.txt'%m
    if not os.path.exists(p):
        subprocess.run('./hubx %s %d 0 200000 > %s'%(m,steps,p),shell=True)
    s=[]
    for line in open(p):
        a=line.split()
        if a[0] in ('H','END','HALT','TAPE'): continue
        d=int(a[3])
        if d>=D0 and a[2]!='?': s.append((int(a[0]),d))
    return s
def best(A,B):
    res=[]
    for flip in (0,1):
        for k in range(-60,61):
            pairs=[(A[i],B[i+k]) for i in range(max(0,-k),min(len(A),len(B)-k,N))]
            if len(pairs)<50: continue
            sideok=[(a,b) for a,b in pairs if a[0]^flip==b[0]]
            if len(sideok)<0.8*len(pairs): continue
            # fit affine on per-side using the most common (ratio,offset) from consecutive-difference pairs
            cnt=collections.Counter()
            for (a1,b1),(a2,b2) in zip(sideok,sideok[1:]):
                if a1[0]==a2[0] and a2[1]!=a1[1]:
                    r=F(b2[1]-b1[1],a2[1]-a1[1])
                    cnt[(r,b1[1]-r*a1[1])]+=1
            if not cnt: continue
            (r,c),_=cnt.most_common(1)[0]
            ok=sum(1 for a,b in pairs if a[0]^flip==b[0] and b[1]==r*a[1]+c)
            res.append((ok/len(pairs),len(pairs),flip,k,str(r),str(c)))
    res.sort(reverse=True); return res[:3]
if __name__=='__main__':
    a,b=sys.argv[1],sys.argv[2]
    A,B=seq(a),seq(b)
    print(len(A),len(B),best(A,B))
