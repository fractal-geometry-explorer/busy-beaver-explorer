import sys,time,collections; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from inv10 import Rof, Rd
from absrle import fmtI
def split(it):
    lv=[]; cur=None
    for x in it:
        if isinstance(x,tuple) and len(x)==3:
            if cur is None or (x[0]==0 and x[1]==0) or (x[0]==1 and x[1]==1): cur=[x]; lv.append(cur)
            else: cur.append(x)
        else: cur=None
    return lv
def fuel(seg):
    ds=seg[::-1]; bad=[]
    for i,d in enumerate(ds):
        r=Rof(ds[i+1:])
        if d[2] < Rd(d,r)+1: bad.append(len(ds)-1-i)
    return bad
def main():
  pass
M=sys.argv[1] if __name__=="__main__" else None
if M is None: raise SystemExit; secs=float(sys.argv[2])
st,s0,k0=first_K(M); cnt=[0]; c=collections.Counter(); t0=time.time(); ex=[]
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    p=parse_tokens(build(*state))
    if p is None: c['noparse']+=1
    else:
        lv=split(p[0]); nb=0
        for j,s in enumerate(lv):
            b=fuel(s)
            if b:
                nb+=1; key=(j==len(lv)-1, tuple('top' if i==0 else ('lsb' if i==len(s)-1 else 'mid') for i in b))
                c[key]+=1
                if len(ex)<6: ex.append((cnt[0],j,len(lv),[s[i] for i in b][:3],fmtI(p[0][:10],p[1],p[2])[:200]))
        c['ok' if nb==0 else 'fail']+=1
    return time.time()-t0<secs
drive(st,s0,k0,log); print(cnt[0],c)
for e in ex: print(e)
