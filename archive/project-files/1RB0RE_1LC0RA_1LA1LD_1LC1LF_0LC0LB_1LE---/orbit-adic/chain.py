import sys, collections, time, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spl, pickle
from tm import step
BIG=3*10**6
def nxt(T,r):
    s=step(BIG+5+r,T)
    return 'H' if s=='H' else s[1]
def size(t): return sum(t)+len(t)
def explore(B):
    succ={};dist={():0};q=collections.deque([()])
    while q:
        T=q.popleft(); out=[]
        for r in range(3):
            n=nxt(T,r); out.append(n)
            if n!='H' and size(n)<=B and n not in dist:
                dist[n]=dist[T]+1; q.append(n)
        succ[T]=out
    return succ,dist
def solve(succ):
    idx={t:i for i,t in enumerate(succ)}; N=len(idx)
    rows=[];cols=[];bh=np.zeros(N);bout=np.zeros(N)
    for T,out in succ.items():
        for n in out:
            if n=='H': bh[idx[T]]+=1/3
            elif n==(): pass
            elif n in idx: rows.append(idx[T]);cols.append(idx[n])
            else: bout[idx[T]]+=1/3
    P=sp.csr_matrix((np.full(len(rows),1/3),(rows,cols)),shape=(N,N))
    A=sp.identity(N,format='csr')-P
    lu=spl.splu(A.tocsc())
    ones=np.ones(N)
    v=lu.solve(ones); h=lu.solve(bh); o=lu.solve(bout)
    # expected visits per excursion from [] : row of (I-P)^-1 at index of () -> solve transpose
    e=np.zeros(N); e[idx[()]]=1
    vis=lu.solve(e,trans='T')
    i0=idx[()]
    return dict(N=N,meanexc=v[i0],ph=h[i0],pout=o[i0],vis=vis,idx=idx)
if __name__=='__main__':
    B=int(sys.argv[1]); t0=time.time()
    succ,dist=explore(B)
    R=solve(succ)
    print(f"B={B} tails={R['N']} meanexc={R['meanexc']:.6f} halt/exc={R['ph']:.4e} hazard={R['ph']/R['meanexc']:.4e} leave/exc={R['pout']:.3e} ({time.time()-t0:.0f}s)",flush=True)
    pickle.dump((succ,dist,R['vis'],R['idx']),open(f"chain_{B}.pkl","wb"))
