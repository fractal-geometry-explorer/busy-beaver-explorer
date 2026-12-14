import sys; sys.path.insert(0,'.')
from fit import Fitter
D,o,i='D','o','i'
def stepa(a,c): return 2*a-2 if c==D else (2*a if c==o else (a-1)//2)
def stepo(a,c): return ((i if a%2==0 else o) if c==i else D)
def bits(a):
    out=[]
    while a>=2: out.append(o if a%2==0 else i); a//=2
    return out
def phi(T):
    a=4; out=[]; legal=True
    for c in T:
        if a<(7 if c==i else 3): legal=False
        out.append(stepo(a,c)); a=stepa(a,c)
    return out+bits(a), legal and a>=3
if __name__=="__main__":
    E=[[o,o]]
    for n in range(int(sys.argv[1])): E.append(phi(E[-1])[0])
    f=Fitter([D,o,i],{D:2,o:2,i:'1/2'},phi,E,late=int(sys.argv[2]))
    print('prefix',f.p,'suffix',f.s,'lengths',[len(w) for w in f.late])
    best=[];fails=0
    import time; t0=time.time(); k=0
    for t in f.templates():
        k+=1
        tried,bad=f.test(t,n=30)
        if bad: fails+=1
        if tried>=20 and bad==0:
            tried,bad=f.test(t,n=400,seed=7)
            if tried>=100 and bad==0: best.append((t,tried)); print('survivor',t,tried,flush=True)
        if len(best)>=5 or time.time()-t0>float(sys.argv[3]): break
    print('templates tried',k,'refuted',fails,'survivors',len(best))
