import random, itertools
def parse(s):
    T={}
    for i,g in enumerate(s.split('_')):
        for b in range(2):
            t=g[3*b:3*b+3]
            T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
def flip(T): return {k:(None if v is None else (v[0],-v[1],v[2])) for k,v in T.items()}
def D(n): return [1]+[1,1]*n+[0,0]
def S(n): return [1]+[0,1]*(1+n)
def PL(n): return [1,0]*(n+4)+[1,1]*n+S(0)+S(0)
P=lambda w,k: w*k
def cfg(mode,lw,rw,q):
    # returns (tape list, head index, state), tape is lw+ctx+rw
    if mode=='R': return (lw+[0,1,0,0]+rw, len(lw), q)
    if mode=='L': return (lw+[1]+rw, len(lw)-1, q)
    if mode=='J': return (lw+[1,0,0]+rw, len(lw)-1, q)
def run(T,start,target,maxs=20000):
    tape,h,q=start; tt,th,tq=target
    PAD=2000
    tp=dict(enumerate(tape)); off=0
    tgt={i:v for i,v in enumerate(tt) if v}
    # compare: state==tq, head==th, nonzero cells == tgt
    nz={i:v for i,v in tp.items() if v}
    for s in range(maxs+1):
        if q==tq and h==th and nz==tgt and s>0: return s
        b=nz.get(h,0); a=T[(q,b)]
        if a is None: return -1
        w,d,q2=a
        if w: nz[h]=1
        else: nz.pop(h,None)
        h+=d; q=q2
        if h<0: return -2   # fell off the left (l must be 0inf-extended; treat as region left of 0) 
    return None
def rv(w): return w[::-1]
def rl(k): return [random.randint(0,1) for _ in range(k)]
# rules: name -> fn(rand params) -> (mode0,l0,r0, mode1,l1,r1)
def mk(l,r,R):
    return R
RULES={
 'right': lambda l,r,n: ('R',l,D(n)+r,'R',l+rv(S(n)),r),
 'left': lambda l,r,n: ('L',l+rv(S(n)),r,'L',l,D(n)+r),
 'blank': lambda l,r,n: ('R',l,[0,0,0]+r,'L',l,D(0)+D(0)+r),
 'even': lambda l,r,n: ('R',l,[1,1]*(1+n)+[0,0]+r,'L',l,D(1+n)+[1,0]+r),
 'restart': lambda l,r,n: ('L',l+rv([1,1,1])+rv([1,0]*(1+n)),r,'R',l+rv([1,0]*(1+n)),r),
 'collision': lambda l,r,n: ('L',l+rv([0,0,1,1,0,1]),r,'J',l,[1,1,1,1]+r),
 'leftJ': lambda l,r,n: ('J',l+rv(S(n)),r,'L',l,D(1+n)+r),
 'turnB': lambda l,r,n: ('L',l+rv([1,1]),D(n)+r,'R',l+rv([1,0]*(1+n)),r),
 'turnJ': lambda l,r,n: ('J',l+rv([1,1,1])+rv([1,0]*n),r,'R',l+rv([1,0]*(1+n)),r),
 'finishP': lambda l,r,n: ('L',l+rv(S(0))+rv([0,1])+rv([1,0]*(1+n)),r,'J',l,D(1+n)+r),
 'defect0': lambda l,r,n: ('R',l,[1,0]+D(0)+[1]+[1,1]*n+[0]+r,'J',l,[1,1,1,1]+D(n)+[1]+r),
 'defect1': lambda l,r,n: ('R',l,[1,0]+D(1)+[1]+[1,1]*n+[0]+r,'L',l,D(0)+D(0)+D(1+n)+[1]+r),
 'defect2': lambda l,r,n: ('R',l,[1,0]+D(2+n)+[1]+[1,1]*n+[0]+r,'R',l+rv(S(0))+rv(S(0))+rv([1,1]*n)+rv([1,0]*(2+n)),[1]+r),
 'defect_blank0': lambda l,r,n: ('R',l,[1,0]+D(0)+[0,0]+r,'R',l+rv(S(0))+rv([1,0,0,1]),r),
 'defect_blankS': lambda l,r,n: ('R',l,[1,0]+D(1+n)+[0,0]+r,'R',l+rv(S(0))+rv(S(0))+rv([1])+rv([1,1]*n)+rv([1,0]),r),
 'paired': lambda l,r,n: ('R',l,[1,0]*(2*n)+D(n)+r,'R',l+rv(S(0))+rv([1,1,0,1]*n)+rv([1,0]*n),r),
 'collide': lambda l,r,n: ('R',l,[1,0]+D(0)+D(0)+r,'J',l,D(2)+[1,0]+r),
 'pairR': lambda l,r,n: ('R',l,[1,0]+D(2+n)+D(2+n)+r,'R',l+rv(PL(n)),[1,0]+r),
}
def test(T,name,qs,trials=6):
    f=RULES[name]
    for t in range(trials):
        n=t%4; l=[1]+rl(random.randint(0,8)); r=rl(random.randint(0,8))
        m0,l0,r0,m1,l1,r1=f(l,r,n)
        pad=[0]*0
        st=cfg(m0,[0]*30+l0,r0,qs[m0]); tg=cfg(m1,[0]*30+l1,r1,qs[m1])
        res=run(T,st,tg)
        if res is None or res<0: return False
    return True
if __name__=='__main__':
    import sys
    H=flip(parse('1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---'))  # src_tm itself is the source; it's run directly
    H=parse('1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---')
    qs={'R':0,'L':1,'J':2}
    for nm in RULES: print(nm,test(H,nm,qs))
