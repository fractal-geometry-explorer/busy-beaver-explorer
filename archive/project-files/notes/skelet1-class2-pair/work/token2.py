import sys,pickle,time; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import split, step
from counter import next_special, fast_forward, value
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
OV={'wall','O-M0','O-M1'}; births=[20,2000,6000]; toks={}; lastbigK=None; t0=time.time()
N=int(sys.argv[1])
for n in range(N):
    top,seg=split(it); ds=seg[::-1]; X=value(ds); j,why=next_special(ds,X); K=j-1
    if K>2**100: lastbigK=K
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    L=len(it); it2,a,b,r=step(it,a,b)
    if r in OV:
        for bn in births:
            if bn not in toks and n>=bn: toks[bn]=[0,'v',None]
            elif bn in toks and toks[bn] is not None:
                q,w,_=toks[bn]; toks[bn]=[q,'u',None] if w=='v' else [q+1,'v',None]
    elif r=='drop':
        qb=why
        for bn in toks:
            if toks[bn] is not None and qb<toks[bn][0]: toks[bn][0]-=1
    it=it2
    if n%2000==0 or n==N-1:
        t,s=split(it); d=s[::-1]; c=cut(it); cq=len(it)-1-c
        out=[]
        for bn,tk in sorted(toks.items()):
            if tk is None: continue
            q,w,_=tk
            if q>=len(d): out.append((bn,'gone')); toks[bn]=None; continue
            val=d[q][2] if w=='v' else d[q][1]
            out.append((bn,q,cq-q,val.bit_length(),(val<<q).bit_length()-lastbigK.bit_length()))
        print(n,'%.0fs'%(time.time()-t0),'n_run',len(d),'(birth, q, cutq-q, log2 val, log2 lambda):',out,flush=True)
