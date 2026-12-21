import sys
from functools import lru_cache
from tm import T, call
sys.setrecursionlimit(100000)

@lru_cache(maxsize=None)
def seg(w):
    """one call on 01 F> w X with X opaque. returns (w',k) or None (undefined) or 'HALT'"""
    full=[0,1]+[int(c) for c in w]; n=len(w)
    pos=2; s='F'; k=0; steps=0
    while True:
        if pos>=n+2:
            if s=='F' and full[n]==0 and full[n+1]==1:
                k+=1; full[n]=0; full[n+1]=0; pos=n-1; s='A'
                if pos<0: return None
                continue
            return None
        b=full[pos]; tr=T[(s,b)]
        if tr is None: return 'HALT'
        full[pos]=tr[0]; pos+=tr[1]; s=tr[2]; steps+=1
        if steps>200000: return None
        if pos<0:
            if s=='A' and full[0]==0 and full[1]==0:
                return (''.join(map(str,full[2:])),k,steps)
            return None

MAXL=80
@lru_cache(maxsize=None)
def gear(l):
    """if l is a phase of a gear: return (phases list, passes list) starting at l"""
    ph=[l]; ps=[]; st=[]
    cur=l
    for _ in range(8):
        r=seg(cur)
        if not isinstance(r,tuple): return None
        ps.append(r[1]); st.append(r[2]); cur=r[0]
        if cur==l: return (tuple(ph),tuple(ps),tuple(st))
        if cur in ph: return None
        ph.append(cur)
    return None

STEPS=[0]
def blankcalls(w,k):
    for _ in range(k):
        r=call(w,maxsteps=10**8); STEPS[0]+=r[3]
        if r[0]!='A' or r[1]!='00': raise Exception('end call failed %s %s'%(w,r[:2]))
        w=r[2]
    return w

STATS={'transient':0,'gear':0,'end':0}
def process(w,k):
    """apply k calls to word w (blank to the right). iterative over letters."""
    out=[]
    while k>0:
        if w.strip('0')=='' and False: pass
        l=None
        for L in range(1,min(MAXL,len(w))+1):
            r=seg(w[:L])
            if isinstance(r,tuple): l=w[:L]; break
            if r=='HALT': raise Exception('HALT reachable in letter '+w[:L])
        if l is None:
            if len(w.rstrip('0'))>40: raise Exception('no letter found, long rest: '+w[:100]+' k=%d'%k)
            STATS['end']+=1
            out.append(blankcalls(w,k)); return ''.join(out)
        g=gear(l)
        rest=w[len(l):]
        if g is not None:
            STATS['gear']+=1
            ph,ps,st=g; n=len(ph); turns,rem=divmod(k,n)
            j=turns*sum(ps)+sum(ps[:rem]); STEPS[0]+=turns*sum(st)+sum(st[:rem])
            out.append(ph[rem]); w=rest; k=j
        else:
            STATS['transient']+=1
            l2,j,s0=seg(l); STEPS[0]+=s0
            rest2=process(rest,j)
            w=l2+rest2; k-=1
    out.append(w)
    return ''.join(out)
