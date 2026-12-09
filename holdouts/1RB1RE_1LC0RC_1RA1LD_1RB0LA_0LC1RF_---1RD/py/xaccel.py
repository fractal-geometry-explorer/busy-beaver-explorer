"""Accelerated chunk model of 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD (and its twin, which has the same sweep starts).

Between irregular sweeps the run is the base-4 counter of `xmodel2.py`: t increments at once in closed form (digits,
block changes, step count), stopping before a digit 1 would find no pair after it or the carry would reach the end
token.  A bulk that leaves the digits as they were (a fused pair absorbing the carry) is repeated r times at once
(`cycle_jump`).  Other sweeps are done one by one with `xmodel2.sweep`; step counts per rule were fitted on the exact
run (all sweeps up to 3e10 agree).

    python3 xaccel.py check run.txt      # every state the accelerator lands on against the exact run (simc.c)
    python3 timers.py 2000               # overflows and top resets to 10^2000 steps (about 3 minutes)
"""
import sys
from xmodel import norm, parse
from xmodel2 import sweep, digits, split_end
sys.set_int_max_str_digits(0)
DIG={'a':0,'b':1,'ab':2,'bb':3}; WRD={v:k for k,v in DIG.items()}
TOP={'aE4':0,'bE4':1}
def floor_sum(n,m,a,b):
    """sum_{i=0}^{n-1} floor((a i + b)/m), a,b >= 0"""
    ans=0
    while True:
        if a>=m: ans+=(n-1)*n//2*(a//m); a%=m
        if b>=m: ans+=n*(b//m); b%=m
        y_max=a*n+b
        if y_max<m: break
        n,b=y_max//m, y_max%m
        m,a=a,m
    return ans
def N(r,M,lo,hi):
    """#k in (lo,hi] with k = r mod M"""
    if hi<=lo: return 0
    return (hi-r)//M-(lo-r)//M
def expand(cs):
    """lead block, digit list and blocks (the digits inside the end word too, with empty blocks), and the end
    token, of a canonical list with lead b; else None"""
    if cs[0][0]!='b' or cs[-1][1]!=0: return None
    d=[];B=[cs[0][1]]
    for w,n in cs[1:-1]:
        x=digits(w)
        if x is None: return None
        for y in x[:-1]: d.append(DIG[y]); B.append(0)
        d.append(DIG[x[-1]]); B.append(n)
    se=split_end(cs[-1][0])
    if se is None: return None
    for y in se[0]: d.append(DIG[y]); B.append(0)
    return d,B
def endtok(cs): return split_end(cs[-1][0])[1]
def regular(cs): return expand(cs) is not None
def events(K,j):
    """changes of block j (j=0 lead, 1..K-1): list of (r, M, delta) over increments k (new value)"""
    ev=[]
    if j>=1: ev.append((2*4**(j-1),4**j,-1))
    if j+1<=K-1:
        ev.append((0,4**(j+1),+1)); ev.append((2*4**j,4**(j+1),+1))
    return ev
def first_zero(B,ev,v,limit):
    """smallest T<=limit such that the block after increment v+T is 0 (it moves by +-1 per increment), else None"""
    if not any(d<0 for r,M,d in ev): return None
    P=max(M for r,M,d in ev)
    # events in one period of k, sorted by residue mod P
    per=sorted(((r+i*M)%P,d) for r,M,d in ev for i in range(P//M))
    net=sum(d for _,d in per); 
    k=v; val=B
    def step_events(k,val,kend):
        # events in (k,kend] one by one (few)
        es=[]
        for r,M,d in ev:
            x=k+((r-k-1)%M)+1
            while x<=kend: es.append((x,d)); x+=M
        es.sort()
        for x,d in es:
            val+=d
            if val<=0: return x,val
        return None,val
    # partial period to the next multiple of P
    kend=min(v+limit,(k//P+1)*P)
    z,val=step_events(k,val,kend)
    if z is not None: return z-v
    k=kend
    if k>=v+limit: return None
    # whole periods; min prefix within a period
    pre=0; mn=0
    for _,d in per:
        pre+=d; mn=min(mn,pre)
    if net>=0 and val+mn>0: return None
    if net<0:
        j=max(0,(val+mn-1)//(-net)) # periods that keep val+mn>=1
        j=min(j,(v+limit-k)//P)
        k+=j*P; val+=j*net
    while k<v+limit:
        kend=min(v+limit,k+P)
        z,val=step_events(k,val,kend)
        if z is not None: return z-v
        k=kend
        if net>=0 and val+mn>0: return None
    return None
def bulk(cs):
    """returns (T, steps, new cs) for the longest run of sweeps that are all the digit rules (T>=1), or None"""
    d,B=expand(cs)
    K=len(d)+1   # digits 1..K-1
    if K<2: return None
    v=sum(x*4**i for i,x in enumerate(d))
    lim=4**(K-1)-1-v       # increments before the carry reaches the end token
    if lim<=0: return None
    T=lim
    for j in range(1,K):
        z=first_zero(B[j]+1,events(K,j),v,T)     # a b-turn of digit j would find an empty block
        if z is not None: T=min(T,z-1)
    if T<=0: return None
    lo,hi=v,v+T
    steps=24*T
    for j in range(1,K): steps+=28*N(0,4**j,lo,hi)
    for i in range(1,K): steps+=28*N(2*4**(i-1),4**i,lo,hi)
    # sum of block lengths crossed
    for j in range(K):
        Mj=4**j
        s1=lo//Mj+1; s2=hi//Mj   # sweeps k=Mj*s, s in [s1,s2]
        if s2<s1: continue
        n=s2-s1+1
        tot=B[j]*n
        for r,M,dl in events(K,j):
            # sum over s of N(r,M,lo,Mj*s-1) = floor((Mj*s-1-r)/M) - floor((lo-r)/M)
            # floor((Mj*(s1+i) -1 - r)/M), i=0..n-1 ; make numerator nonnegative by shifting
            b0=Mj*s1-1-r; sh=0
            if b0<0: sh=(-b0)//M+1; b0+=sh*M
            fs=floor_sum(n,M,Mj,b0)-sh*n
            tot+=dl*(fs-n*((lo-r)//M))
        steps+=18*tot
    # new state
    for j in range(K):
        for r,M,dl in events(K,j): B[j]+=dl*N(r,M,lo,hi)
    v2=hi
    dd=[(v2//4**i)%4 for i in range(K-1)]
    new=[('b',B[0])]+[(WRD[dd[i]],B[i+1]) for i in range(K-1)]+[(endtok(cs),0)]
    return T,steps,norm(new)
STEPC={'Ta':24,'Tab':24,'Tb':52,'BE3':52,'CE4':32,'CE1':24}
OVFC={'BE4':65}
def single_steps(cs,rule):
    """steps of one sweep: formulas fitted on the exact run (every sweep up to 3e10 steps agrees): S = lead block +
    blocks of the carried digits, m = carried digits"""
    base=rule.split('+')[0]
    if base=='L5' or base=='L5E': return 18*cs[0][1]+34,True
    if base in ('Laa','L0','Lbb'): return {'Laa':14,'L0':24,'Lbb':52}[base],True
    ex=[]
    for w,n in cs[1:-1]:
        d=digits(w); ex+=[(x,0) for x in d[:-1]]+[(d[-1],n)]
    ex+=[(x,0) for x in split_end(cs[-1][0])[0]]
    i=0
    while i<len(ex) and ex[i][0]=='bb': i+=1
    S=cs[0][1]+sum(x for _,x in ex[:i]); m=i
    if base in STEPC: return 18*S+28*m+STEPC[base], True
    if base in OVFC: return 28*S+38*m+OVFC[base], True
    return 18*cs[0][1],False
def cycle_jump(c1, c2, T, st):
    """c1 -> c2 was one bulk of T sweeps and st steps that left the digits as they were: repeat it r more times
    at once while every block stays far from running out; returns (r, steps, new cs) or None"""
    e1, e2 = expand(c1), expand(c2)
    if e1 is None or e2 is None or e1[0] != e2[0] or c1[-1][0] != c2[-1][0]: return None
    if [w for w, _ in c1] != [w for w, _ in c2]: return None
    d, B1 = e1; B2 = e2[1]
    D = [b2 - b1 for b1, b2 in zip(B1, B2)]
    if not any(x < 0 for x in D): return None
    r = min((B2[j] - (T + 2)) // (-D[j]) for j in range(len(D)) if D[j] < 0)
    if r < 1: return None
    K = len(d) + 1
    v = sum(x * 4 ** i for i, x in enumerate(d))
    per = sum(18 * N(0, 4 ** j, v, v + T) * D[j] for j in range(K))
    steps = r * st + r * (r + 1) // 2 * per
    B = [B2[j] + r * D[j] for j in range(len(D))]
    # rebuild: same words, blocks of the expanded digits
    new = [(c2[0][0], B[0])]
    i = 1
    for w, n in c2[1:-1]:
        nd = len(digits(w))
        new.append((w, B[i + nd - 1])); i += nd
    new.append(c2[-1])
    return r, steps, new
def run(cs, k, maxk, cb=None, maxsweeps=None):
    import collections
    sw = 0; exact = True; rules = collections.Counter()
    while k < maxk:
        b = bulk(cs) if regular(cs) else None
        if b and b[0] >= 2:
            T, st, new = b
            cj = cycle_jump(cs, new, T, st)
            cs = new; k += st; sw += T; rules['bulk'] += T
            if cb: cb(k, cs)
            if cj:
                r, st2, new2 = cj
                cs = new2; k += st2; sw += r * T; rules['cycle'] += r
        else:
            r = sweep(cs)
            if r is None: return ('STUCK', k, cs, sw, rules)
            st, ex = single_steps(cs, r[0]); exact &= ex
            cs = r[1]; k += st; sw += 1; rules[r[0]] += 1
        if cb: cb(k, cs)
    return ('OK', k, cs, sw, rules, exact)
if __name__=='__main__':
    if sys.argv[1]=='check':
        L={k:cs for k,cs in (parse(l) for l in open(sys.argv[2]) if not l.startswith('HALT'))}
        stats=[0,0]
        def cb(k,cs):
            if k in L:
                stats[0]+=1
                if L[k]!=cs: stats[1]+=1; print('DIFF',k,cs,L[k]); sys.exit()
            elif k<=max(L): print('step count not in the run',k,cs); sys.exit()
        r=run([('<5>',2),('aE4',0)],301,max(L),cb)
        print(r[0],r[1],'states compared',stats)
