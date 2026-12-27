"""The fast run on lists of runs, as a prototype of lean/Fast.lean.  A number is (c, variables).  When the tape with its large
numbers left out comes back, the large numbers become variables, one round is replayed on them, and K rounds are made at once.
usage: python3 fastrun.py BITS SECONDS    (2000 60 takes 20 s and prints how the numbers grow and which rounds are used)"""
import sys,time,math
class Fail(Exception):pass
def k_(c):return (c,())
ONE=(1,());
def add(a,b): return (a[0]+b[0], a[1]+b[1] if a[1] and b[1] else a[1] or b[1])
def push(s,v,n=ONE):
    if s and s[-1][0]==v: s[-1]=(v,add(s[-1][1],n))
    else: s.append((v,n))
def pop(s):
    if not s: return (0,())
    v,n=s[-1]
    if n==ONE: s.pop()
    else:
        if n[0]==0: raise Fail('count')
        s[-1]=(v,(n[0]-1,n[1]))
    return v
def bump(s,k): v=pop(s); push(s,(v[0]+k,v[1]))
STAT={}
def step(q,l,r):
    """one macro rule; returns (state, cost as (c,{var:coef}))"""
    if q=='A':
        if l and l[-1][0]==ONE and r and r[-1][0][0]>0:
            v,n=r.pop(); pop(l); push(l,v,n); push(l,ONE); return 'A',(v,n)
        a=pop(r)
        if a[0]>0:
            b=pop(l); push(l,add(b,(a[0]-1,a[1]))); push(l,ONE); return 'A',(a,ONE)
        if a[1]: raise Fail('zero?')
        bump(l,1); b=pop(r)
        if b[0]>0: push(r,(b[0]-1,b[1])); push(r,(0,())); return 'E',2
        if b[1]: raise Fail
        bump(r,1); return 'C',2
    if q=='C':
        m=pop(l)
        if m[1]: raise Fail('C var')
        m=m[0]
        if m==0: return None,0
        if m==1: bump(r,2); return 'E',2
        if m==2: bump(r,3); return 'C',3
        if m==3:
            if r and l and l[-1][0]==(4,()):
                n=l.pop()[1]; push(l,(3,())); push(r,(4,()),n); return 'C',('3',n)
            bump(r,1);push(r,(0,()));bump(l,2);return 'E',6
        if m==4: bump(r,2);push(r,ONE);bump(l,1);return 'A',7
        if m==5:
            if r and r[-1][0]==(4,()) and l and l[-1][0]==(6,()):
                n=l.pop()[1]; pop(r); push(r,(6,()),n); push(r,(4,())); push(l,(5,())); return 'C',('5',n)
            bump(r,2);push(r,(0,()),(3,()));bump(l,1);return 'E',7
        if m==6: bump(r,1);push(r,(0,()),(5,()));bump(l,1);return 'E',22
        k=(m-1)//6; bump(r,1)
        if k>1: push(r,(5,()),(k-1,()))
        push(r,(4,()));push(l,(m-6*k,())); return 'C',32*k
    m=pop(l)
    if m[0]>=3: push(l,(m[0]-2,m[1]));push(r,ONE);return 'A',7
    if m[1]: raise Fail('E var')
    m=m[0]
    if m==0:bump(l,1);return 'A',1
    if m==1:bump(l,1);bump(r,1);return 'A',4
    bump(l,1);push(r,(0,()),(2,()));return 'E',4
def num(x): return str(x[0])+''.join('+x%d'%i for i in x[1])
def show(s): return ' '.join(num(v)+('^'+num(n) if n!=ONE else '') for v,n in reversed(s))
CT,VT=8,40   # counts from CT on / values from VT on are taken as variables
CM,VM=5,30   # the part that stays constant
def shape(q,l,r):
    f=lambda s:tuple((v[0] if v[0]<VT else -1, n[0] if n[0]<CT else -1) for v,n in s)
    return (q,f(l),f(r))
def abstract(l,r):
    vals=[]
    def f(s):
        o=[]
        for v,n in s:
            if v[0]>=VT: vals.append(v[0]-VM); v=(VM,(len(vals)-1,))
            if n[0]>=CT: vals.append(n[0]-CM); n=(CM,(len(vals)-1,))
            o.append((v,n))
        return o
    return f(l),f(r),vals
def try_jump(q,l,r,P):
    L,R,vals=abstract(l,r); L0,R0=list(L),list(R); q0=q
    try:
        for _ in range(P):
            q,_c=step(q,L,R)
            if q is None:return None
    except Fail as e: return None
    if q!=q0 or len(L)!=len(L0) or len(R)!=len(R0): return None
    d=[]
    for (v,n),(v0,n0) in zip(L+R,L0+R0):
        for a,a0 in((v,v0),(n,n0)):
            if a[1]!=a0[1]:return None
            if a0[1]: d.append((a0[1][0],a[0]-a0[0]))
            elif a!=a0:return None
    K=None
    dd=dict(d)
    for i,x in dd.items():
        if x<0: K=min(K,vals[i]//-x) if K is not None else vals[i]//-x
    if K is None: return 'INF'
    if K<2: return None
    nv=[vals[i]+K*dd[i] for i in range(len(vals))]
    f=lambda s:[(( v[0]+nv[v[1][0]],()) if v[1] else v, (n[0]+nv[n[1][0]],()) if n[1] else n) for v,n in s]
    def norm(s): return [t for t in s if t[1][0]>0]
    return norm(f(L0)),norm(f(R0)),K
def main(maxbits,maxt):
    q='A';l=[];r=[];seen={};i=0;ms=0;js=0;t0=time.time();cert=[];rep=0
    from collections import Counter
    plain=0;PER=Counter();nxt=20
    while time.time()-t0<maxt:
        if q=='A' and l and l[-1][0]==ONE:
            sh=shape(q,l,r)
            if sh in seen:
                P=ms-seen[sh]
                if P<2000:
                  o=try_jump(q,l,r,P); rep+=P
                  if o=='INF': print('INFINITE');return
                  if o:
                    l,r,K=o;cert.append((plain,P,K));plain=0;js+=1;seen={};PER[P]+=1
                    continue
            seen[sh]=ms
        q,_=step(q,l,r);ms+=1;plain+=1
        if q is None: print('HALT');return
        if len(seen)>5000: seen={}
        if ms%2000==0:
            b=max([1]+[max(v[0].bit_length(),n[0].bit_length()) for v,n in l+r])
            if b>=nxt: print(f"bits {b} macro {ms} jumps {js} replay {rep} blocks {len(l)+len(r)} {time.time()-t0:.1f}s",flush=True); nxt=b*1.5
            if b>maxbits:break
    print(show(l)[:300],'|',show(r)[:1500]); print(ms,js,rep,PER.most_common(40))
    return cert
if __name__=='__main__':
    main(int(sys.argv[1]),float(sys.argv[2]))
