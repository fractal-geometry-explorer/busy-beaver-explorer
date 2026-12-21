# abstract simulation of the 69-type filling regime at size N' = 2n+1, driven by the steady law of A-size n
import sys; sys.path.insert(0,'.')
from law import ulist
def Z2(N): return 0 if N == 0 else 12 + sum(2 * 4**j for j in range(2, N + 1))
def make(n):
    N=2*n; Np=2*n+1; X=4**Np; U=ulist(n,max(200,n))
    T=lambda J: 4*n-7+2*J+6+sum(2*4**k+4 for k in range(2,n-1))+29
    def D(kind, m):   # driver from pass with lower list length m (kind = this pass) to the next
        dy0=4**(n+2)*(U[m]-U[m-1]); Jp=4**(n-1)-1-(4*U[m-1]+5)
        yend=4**n-U[m]+2*n-4; exh=2*yend+Z2(n-1)+8
        return dy0-T(Jp)//2+exh//2+2*N-(14 if kind=='A' else 3)
    def step(kind, land, P):
        ws=list(P)+([-2,-(X//4)-2] if kind=='A' else [])
        e=4*land+(10 if kind=='A' else 0)-3*ws[0]; out=[e]; why='list end'
        if not (0<=e<=X-(2*Np+5)): return [], 'first entry %s'%('DANGER' if X-(2*Np+5)<e<=X else 'out')
        for w in ws[1:]:
            u=4*e-3*w
            if u<0: why='u<0'; break
            if u>X: why='u>X'; break
            if u>X-(2*Np+5): why='DANGER'; break
            out.append(u); e=u
        return out, why
    return dict(N=N,Np=Np,X=X,U=U,D=D,step=step)
def run(n, kind, land, P, m, passes, verbose=True):
    S=make(n); X=S['X']; res=[]
    for p in range(passes):
        es,why=S['step'](kind,land,P)
        res.append((kind,m,land,es,why))
        if verbose: print(kind,'m',m,'len',len(es),why,'pos',['%.3g'%(e/X) for e in es[-3:]])
        if not es: break
        land=-3*land+S['D'](kind,m); kind='B' if kind=='A' else 'A'; m+=1; P=es
    return res
if __name__=='__main__':
    import os
    from logs import L
    from law import runs
    n=70; Np=141; X=4**Np
    def real(k):
        lg=L[k-1]; idx=[i for i,e in enumerate(lg) if e[0]=='over' and e[1][0]==Np]
        j=idx[0]-1
        while lg[j][0] in ('gap','inc'): j-=1
        R=dict((nn,Js) for nn,Js in runs(lg)); 
        return [X-lg[i][3][1] for i in idx], lg[j][1][1], len(R.get(n,[]))
    P,_,_=real(268); us,land,m=real(284)
    print('seed m(284) =',m)
    res=run(n,"A",land,P,m-1,30)
    ks=list(range(284,700,16))
    for (kind,mm,ld,es,why),k in zip(res,ks):
        r=real(k)[0]
        print(k,kind,'match' if r==es else 'DIFF len %d vs %d'%(len(es),len(r)))
