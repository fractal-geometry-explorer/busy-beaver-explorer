from model import tm
import random, itertools
def norm(r):
    if isinstance(r,tuple) and len(r)==3:
        q,l,Y=r; Y=list(Y)
        while Y and Y[-1]==0: Y.pop()
        return (q,l,Y)
    return r
def glue1(r):
    if not isinstance(r,tuple): return r
    q,l,Y=r
    if q=='C': return ('D',l+2,Y)
    if q=='D': return ('F',l+2,Y)
    if q=='E': return ('B',1,[l]+Y)
    return ('other',q)
def check(name,lhs,rhs,maxk=6,vals=6):
    bad=0;n=0;other=0
    for k in range(0,maxk+1):
        for Y in itertools.product(range(vals),repeat=k):
            Y=list(Y)
            if Y and Y[-1]==0: continue
            a=lhs(Y); 
            if a is None: continue
            b=rhs(Y)
            if isinstance(b,tuple) and b[0]=='other': other+=1; continue
            n+=1
            if norm(a)!=norm(b):
                bad+=1
                if bad<3: print(' mismatch',name,Y,a,b)
    print(name,'checked',n,'bad',bad,'other',other)
if __name__=='__main__':
    check('A11', lambda Y: tm('A',1,1,Y) if Y and Y[0]>=1 else None, lambda Y: glue1(tm('B',2,Y[0],Y[1:])))
