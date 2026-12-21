exec(open('/home/user/work/model/model.py').read())
TBF={'TL':[1,1,0,0],'TD1':[1,1,0,1,1,1,0,0],'TD2':[1,0,1,1,1,0,0],'TD3':[1,1,0,1,1,1,1,0,0]}
def raw_one(L0,R0,nd,T,prefixes):
    L=list(L0); R=list(R0)+[0]*60; q='C'; pad=60
    for s in range(200000):
        k=len(R)-pad-len(T)
        if k>=0 and q=='C' and R[k:k+len(T)]==T and L[len(L)-nd:]==L0[len(L0)-nd:] and tuple(R[:k]) in prefixes:
            return ('inplace',tuple(L[:len(L)-nd]),tuple(R[:k]))
        if q=='A' and len(L)==nd+1 and k>=0 and R[k:k+len(T)]==T and R[0]==0:
            return ('leftA',tuple(R[1:k]))
        if len(L)<nd: return ('deep',)
        if k<0: return ('tail',)
        x=tm[(q,R[0])]
        if x is None: return ('HALT',)
        w,d,n=x; R[0]=w
        if d=='R': L.insert(0,R.pop(0))
        else: R.insert(0,L.pop(0))
        q=n
        if len(R)<pad: R+= [0]*pad
    return ('timeout',)
def topdec(tp,x):
    outs=set()
    for D in TLDEEPS:
        for T in TAILS:
            outs.add(raw_one(TBF[tp]+D,btg(*x)+[1]+[1,1]+T,len(D),T,{(1,1)}))
    return outs
def parse_tail(P):
    # digits (dec form) then a TB form
    P=list(P); out=[]; i=0
    while True:
        for tp,f in TBF.items():
            if P[i:]==f: return tuple(out)+(tp,)
        found=None
        for n in range(2,9):
            for f in range(1,9):
                c=decg(n,f)
                if P[i:i+len(c)]==c: found=((n,f),c)
        if not found: return tuple(out)+('?',tuple(P[i:]))
        out.append(found[0]); i+=len(found[1])
if __name__=='__main__':
    A=[(3,2),(2,2),(3,3),(2,3),(3,4),(4,2),(4,3),(4,4),(2,4),(5,2),(5,3)]
    for tp in TBF:
        for x in A:
            o=topdec(tp,x)
            print(tp,x,[ (r[0],parse_tail(r[1])) if r[0]=='inplace' else r for r in o])
