import sys,time,math
import fast
from fast import *
from collections import Counter
N=int(sys.argv[1]); out=sys.argv[2]
TL=Counter()
orig_seg=fast.seg
w='';total=14;t=time.time();maxT=0;maxTat=0
def proc(w,k):
    global maxT,maxTat
    o=[]
    while k>0:
        l=None
        for L in range(1,min(fast.MAXL,len(w))+1):
            r=fast.seg(w[:L])
            if isinstance(r,tuple): l=w[:L]; break
            if r=='HALT': raise Exception('HALT')
        if l is None:
            if len(w.rstrip('0'))>40: raise Exception('noletter')
            o.append(blankcalls(w,k)); return ''.join(o)
        g=fast.gear(l); rest=w[len(l):]
        if g is not None:
            ph,ps,st=g; n=len(ph); turns,rem=divmod(k,n)
            j=turns*sum(ps)+sum(ps[:rem]); STEPS[0]+=turns*sum(st)+sum(st[:rem])
            o.append(ph[rem]); w=rest; k=j
        else:
            if len(l)>1: TL[len(l)]+=1
            if len(l)>maxT: maxT=len(l); maxTat=rnd
            l2,j,s0=fast.seg(l); STEPS[0]+=s0
            w=l2+proc(rest,j); k-=1
    o.append(w); return ''.join(o)
f=open(out,'w')
for rnd in range(1,N+1):
    s0=STEPS[0]
    w='10'+proc(w,1).rstrip('0')
    total+=STEPS[0]-s0+25
    if rnd%100==0 or rnd==N:
        f.write('%d len=%d log10steps=%.2f maxtransient=%d(at round %d) secs=%.0f\n'%(rnd,len(w),math.log10(total),maxT,maxTat,time.time()-t)); f.flush()
f.write('transient letter lengths: %s\n'%sorted(TL.items()))
f.write('final word: %s\n'%w)
