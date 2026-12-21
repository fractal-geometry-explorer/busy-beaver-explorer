import sys,pickle,time; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep
it0,a0,b0=pickle.load(open('abs_A_5000.pkl','rb'))
TH=2**30; H=2**700
def trim(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return it[:i]+[(1,H,H)]
    return it
def run(tr,N):
    it,a,b=(trim(it0),a0,b0) if tr else (it0,a0,b0); seq=[]; prev=None; n=0
    while len(seq)<N:
        it,a,b,r,k=fstep(it,a,b); n+=1
        if tr:
            it=trim(it)
            if a<H: a=H+a%2
            if b<H: b=H+b%2
        top=tuple(it[:21])
        if top!=prev: seq.append(top); prev=top
    return n,seq
N=int(sys.argv[1])
nt,st=run(True,N); nu,su=run(False,N)
print('top changes',N,'trimmed steps',nt,'untrimmed steps',nu,'same sequence',st==su, 'items untrimmed start',len(it0))
