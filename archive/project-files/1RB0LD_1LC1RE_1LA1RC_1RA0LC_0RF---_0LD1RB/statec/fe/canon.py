import pickle,sys,os,glob
os.environ.setdefault('BFSN','120'); os.environ.setdefault('FARK','6')
from driver import *
Wt=W
def norm_r(r):
    out=[]
    for w,n in r:
        rot=-1
        if len(w)==9 and n>=2 and w!=Wt:
            for j in range(9):
                if w==Wt[j:]+Wt[:j]: rot=j
        if rot>0:
            out.append((Wt[rot:],1)); out.append((Wt,n-1)); out.append((Wt[:rot],1))
        else: out.append((w,n))
    # flatten small items into cells, keep W runs
    res=[]; buf=[]
    for w,n in out:
        if w==Wt and n>=2:
            if buf: res.append((tuple(buf),1)); buf=[]
            res.append((w,n))
        else:
            if n*len(w)>100000: raise Exception('big non-W run %s %d'%(w,n))
            buf.extend(list(w)*n)
    if buf: res.append((tuple(buf),1))
    return res
def canon(c):
    l,r,q,d=c
    if d=='L': l,r,q,d=qk('R',c)
    lc=[]
    for w,n in l: lc.extend(list(w)*n)
    while lc and lc[-1]==0: lc.pop()
    r=norm_r(r)
    k=count_W(r); r0=remove_exact(W,k,r) if k else r
    xs=parse_digits(r0); rest=qm(xs,r0)
    rc=[]
    for w,n in rest:
        if n*len(w)>100000: rc.append(('RUN',w,n))
        else: rc.extend(list(w)*n)
    while rc and rc[-1]==0: rc.pop()
    return (q,tuple(lc),k,tuple(xs),tuple(rc))
