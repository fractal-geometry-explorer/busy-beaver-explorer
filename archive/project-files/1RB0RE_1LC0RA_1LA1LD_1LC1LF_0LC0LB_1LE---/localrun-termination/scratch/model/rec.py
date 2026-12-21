from evf import F
import itertools
S='ABCDEF'
def Fq(q,t,l,Y):
    r,_,_=F(S.index(q),t,l,list(Y))
    return r
def check(name, lhs, rhs, maxn=6, vals=6):
    bad=0; tot=0
    for n in range(0,maxn+1):
        for Y in itertools.product(range(0,vals),repeat=n):
            Y=list(Y)
            if Y and Y[-1]==0: continue
            a=lhs(Y); b=rhs(Y)
            if a is None or b is None: continue
            tot+=1
            if a!=b:
                bad+=1
                if bad<=3: print('  mismatch',name,Y,a,b)
    print(name,'checked',tot,'bad',bad)
def chain(r,t):
    if not isinstance(r,tuple): return r
    q,l,Y=r
    return Fq(q,t,l,Y)
if __name__=='__main__':
    check('B22', lambda Y: Fq('B',2,2,Y) if Y else None,
          lambda Y: chain(Fq('B',2,Y[0],Y[1:]),2) if Y and Y[0]>=1 else None)
