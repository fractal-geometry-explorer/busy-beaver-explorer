"""Exact accelerated run of 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA--- on its wall counter (trusted computation).

Sample points: state D at the left end, reading 1.  There the tape is runs of the block c = 1000 separated by walls,
    c^g0 W1 c^g1 W2 ... Wk c^gk END            (END = 1001 at first)
and a standard wall is one of the five shapes 1001, 1001100, 100110, 10011, 10010 (digits 0..4) or the single 0
(shape 5, left by an overflow).  One sweep (sample to sample), read off the run and checked here against exact runs:

* g0 += 1; the carry runs over the walls in shape 3 (10011), which become 4, to the first wall W_j in another shape;
* W_j moves on: 0 -> 1 (g_j -= 1), 1 -> 2, 2 -> 3, 4 -> 0 (g_{j-1} += 1, g_j -= 1), 5 -> 0 (g_{j-1} -= 1);
* steps: 12 g0 + 43, plus 12 g_i + 30 for each gap g_i the carry crosses, minus 30 if W_j was in shape 5.

So the walls are a base-5 counter whose digits drift: every gap but the first shrinks.  The model is used only while
every gap it reads stays >= TH; every other sweep (a merger of two walls, an overflow of the counter, a wall that is
not standard being reached) is run exactly by the run-length simulator below (shift rules found by simulating one
copy of a word, so they are exact by construction).  Whole digit cycles are done at once: with walls 0..m-1 in
shape 4, the sweeps until wall m moves are an affine map on the gaps (`L(m)`, built from the one-sweep rules).

usage:
  python3 wallrun.py check [N=3e8]   run from blank tape exactly (run-length simulator only) to N, then run the
                                     accelerated model from the first standard sample and check that every state it
                                     passes through is one of the exact samples, with the same step count
  python3 wallrun.py run EXP          accelerated run to 10^EXP steps; prints progress and a JSON summary
"""
import sys, time, json

M="1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---"
def parse(m):
    T={}
    for i,p in enumerate(m.split('_')):
        for b in (0,1):
            s=p[3*b:3*b+3]
            T[(i,b)]=None if s[2]=='-' else (int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
    return T
T=parse(M)

K=4
class RS(list): pass
def push(S,w,n):
    if n<=0: return
    if S and S[-1][0]==w: S[-1][1]+=n
    else: S.append([w,n])
    if len(w)==1 and len(S)>=K and all(len(x[0])==1 and x[1]==1 for x in S[-K:]):
        word=tuple(x[0][0] for x in S[-K:])
        if isinstance(S,RS): word=word[::-1]
        if len(S)>K and S[-K-1][0]==word:
            del S[-K:]; S[-1][1]+=1
        elif len(S)>=2*K and all(len(x[0])==1 and x[1]==1 for x in S[-2*K:-K]) and (tuple(x[0][0] for x in S[-2*K:-K])[::-1] if isinstance(S,RS) else tuple(x[0][0] for x in S[-2*K:-K]))==word:
            del S[-2*K:]; S.append([word,2])

def take(S):
    """remove one copy from the top run of S, return its word"""
    w=S[-1][0]; S[-1][1]-=1
    if S[-1][1]==0: S.pop()
    return w

class RLE:
    def __init__(s,L,R,q,T=T):
        s.L=[list(x) for x in L]; s.R=RS(list(x) for x in R); s.q=q; s.T=T; s.t=0; s.halt=False; s.memo={}
    def cross(s,w,q,d):
        k=(w,q,d)
        if k in s.memo: return s.memo[k]
        c=list(w); p=0 if d==1 else len(w)-1; st=q; n=0; res=None
        while 0<=p<len(c) and n<500:
            a=s.T[(st,c[p])]
            if a is None: break
            c[p]=a[0]; p+=a[1]; st=a[2]; n+=1
        if ((d==1 and p==len(c)) or (d==-1 and p==-1)) and st==q: res=(tuple(c),n)
        s.memo[k]=res; return res
    def step(s):
        R=s.R; L=s.L
        if not R: R.append([(0,),1])
        w,n=R[-1]
        if len(w)>1:
            if n>=2:
                r=s.cross(w,s.q,1)
                if r:
                    R.pop(); push(L,r[0],n); s.t+=r[1]*n; return
                # w^n = w0 (w[1:] w0)^(n-1) w[1:]
                R.pop()
                for b in reversed(w[1:]): R.append([(b,),1])
                push(R,w[1:]+w[:1],n-1); R.append([(w[0],),1])
            else:
                R.pop()
                for b in reversed(w): R.append([(b,),1])
        b=R[-1][0][0]
        a=s.T[(s.q,b)]
        if a is None: s.halt=True; return
        take(R); s.t+=1; s.q=a[2]
        if a[1]==1:
            push(L,(a[0],),1); return
        push(R,(a[0],),1)
        if not L: R.append([(0,),1]); return
        w,n=L[-1]
        if len(w)>1:
            if n>=2:
                r=s.cross(w,s.q,-1)
                if r:
                    L.pop(); push(R,r[0],n); s.t+=r[1]*n
                    # head now left of the run: put the next left cell under the head
                    s._head_left(); return
                L.pop()
                # w^n = w[:-1] (w[-1] w[:-1])^(n-1) w[-1]   (left to right); L nearest last
                for b in w[:-1]: push(L,(b,),1)
                push(L,w[-1:]+w[:-1],n-1); L.append([(w[-1],),1])
            else:
                L.pop()
                for b in w: push(L,(b,),1)
        bit=take(L)[0]; R.append([(bit,),1])
    def _head_left(s):
        """the head has moved left of everything on R: bring the nearest left cell under the head"""
        L=s.L; R=s.R
        if not L: R.append([(0,),1]); return
        w,n=L[-1]
        if len(w)>1:
            take(L)
            for b in w[:-1]: push(L,(b,),1)
            R.append([(w[-1],),1])
        else:
            take(L); R.append([w,1])

SH=["1001","1001100","100110","10011","10010","0"]
P={s:i for i,s in enumerate(SH)}
C=(1,0,0,0)
TH=3

def to_rle(g,w):
    """config: gaps g[0..k], shapes w[0..k-1] (wall i+1 between g[i] and g[i+1]); end marker 1001 after g[k]"""
    R=[]
    for i in range(len(g)):
        if g[i]: R.append([C,g[i]])
        word = SH[w[i]] if isinstance(w[i],int) else w[i]
        for ch in word: push(R,(int(ch),),1) if False else R.append([(int(ch),),1])
    R.reverse()
    return RLE([],R,3)

def from_rle(r):
    """parse the right stack of a sample point into (g, w) or None if not of wall form"""
    segs=[]  # ('b',bit) or ('c',n)
    for wd,n in reversed(r.R):
        if len(wd)==4 and sorted(wd)==[0,0,0,1] and n>=2:
            i=wd.index(1)
            for b in wd[:i]: segs.append(('b',b))
            segs.append(('c',n-1))
            for b in wd[i:]: segs.append(('b',b))
        else:
            for _ in range(n):
                for b in wd: segs.append(('b',b))
    # expand to tokens: greedy as samp.c
    toks=[]; cur=0; wall=''
    i=0
    def peek4(i):
        out=[]; j=i
        while j<len(segs) and len(out)<4:
            if segs[j][0]=='c': out+= [1,0,0,0]; 
            else: out.append(segs[j][1])
            j+=1
        return out
    while i<len(segs):
        k,v=segs[i]
        if k=='c':
            if wall: toks.append(wall); wall=''
            cur+=v; i+=1; continue
        if peek4(i)[:4]==[1,0,0,0] and all(segs[i+m][0]=='b' for m in range(4) if i+m<len(segs)):
            if wall: toks.append(wall); wall=''
            cur+=1; i+=4; continue
        if cur: toks.append(cur); cur=0
        wall+=str(v); i+=1
    if cur: toks.append(cur)
    wall=wall.rstrip('0')
    if wall: toks.append(wall)
    # toks alternate: ints and walls, possibly starting with a wall (gap 0)
    if toks and isinstance(toks[0],str): toks=[0]+toks
    g=[];w=[]
    for j,x in enumerate(toks):
        if j%2==0:
            if not isinstance(x,int): return None,toks
            g.append(x)
        else:
            if not isinstance(x,str): return None,toks
            w.append(x)
    if len(w)!=len(g): return None,toks
    return (g,[P[x] if (x in P and j<len(w)-1) else x for j,x in enumerate(w)]),toks

def fallback(g,w):
    """exact run to the next sample point; returns (steps, (g,w) or None, toks, halted)"""
    r=to_rle(g,w); t0=r.t; first=True
    while True:
        r.step()
        if r.halt: return r.t,None,None,True
        if r.q==3 and r.R and r.R[-1][0][0]==1 and len(r.L)<=1 and all(all(b==0 for b in x[0]) for x in r.L):
            res,toks=from_rle(r)
            return r.t,res,toks,False

TH=TH

class Aff:
    """effect on gaps g[0..n-1]: delta d, cost a.g + b (g at the start), mn: smallest prefix delta per gap,
    req: gaps that must be >= TH at some point (crossed or read)"""
    __slots__=('d','a','b','mn','n')
    def __init__(s,n):
        s.n=n; s.d=[0]*n; s.a=[0]*n; s.b=0; s.mn=[None]*n
    def then(s,o):
        n=max(s.n,o.n); r=Aff(n)
        sd=s.d+[0]*(n-s.n); sa=s.a+[0]*(n-s.n); sm=s.mn+[None]*(n-s.n)
        od=o.d+[0]*(n-o.n); oa=o.a+[0]*(n-o.n); om=o.mn+[None]*(n-o.n)
        r.d=[x+y for x,y in zip(sd,od)]; r.a=[x+y for x,y in zip(sa,oa)]
        r.b=s.b+o.b+sum(x*y for x,y in zip(oa,sd))
        r.mn=[ (y if x is None else x) if y is None else (sd[i]+y if x is None else min(x,sd[i]+y)) for i,(x,y) in enumerate(zip(sm,om))]
        return r
def base_sweep():
    A=Aff(1); A.d=[1]; A.a=[12]; A.b=43; A.mn=[0]; return A
def trans(j,s):
    """transition of wall j from shape s (not 3)"""
    A=Aff(j+2)
    if s==0: A.d[j+1]=-1; A.mn[j+1]=-1
    elif s==4: A.d[j]=1; A.d[j+1]=-1; A.mn[j]=0; A.mn[j+1]=-1
    elif s==5: A.d[j]=-1; A.mn[j]=-1; A.b=-30
    return A
def carry(j):
    """carry from wall j-1 into wall j: crosses g[j]"""
    A=Aff(j+1); A.a[j]=12; A.b=30; A.mn[j]=0; return A

LM={}
def L(m):
    """sweeps from walls 0..m-1 all at shape 4 until wall m receives an increment (wall m's own change excluded)"""
    if m in LM: return LM[m]
    if m==0: r=base_sweep()
    else:
        r=Aff(1)
        for s in (4,0,1,2):
            r=r.then(L(m-1)).then(trans(m-1,s))
        r=r.then(L(m-1)).then(carry(m))
    LM[m]=r; return r

def safe(A,g):
    for i in range(A.n):
        if A.mn[i] is not None and g[i]+A.mn[i]<TH: return False
    return True
def apply(A,g):
    T=A.b+sum(x*y for x,y in zip(A.a,g))
    for i in range(A.n): g[i]+=A.d[i]
    return T

def receive(m,g,w):
    """wall m gets an increment (the delivering sweep already counted up to the carry into m): returns Aff or None"""
    k=len(w); j=m; A=Aff(1)
    while j<k and w[j]==3 and isinstance(w[j],int):
        A=A.then(carry(j+1)) if j+1<k else A
        j+=1
    if j>=k or not isinstance(w[j],int): return None, None
    if w[j]==5 and j==0: return None, None
    A=A.then(trans(j,w[j]))
    return A,j

EV=[]   # at each exact sweep: (digits of the step count - 1, max(g_i, g_i+1), i, g_i, g_i+1) for the adjacent pair of gaps
        # (not the first gap, not the last one) whose larger member is smallest

def run(g,w,T,N,log=None):
    stats={'macro':0,'fb':0}
    while T<N:
        k=len(w); m=0
        while m<k and w[m]==4 and isinstance(w[m],int): m+=1
        done=False
        for mm in range(min(m,k-1),-1,-1):
            A=L(mm)
            R,j=receive(mm,g,w)
            if R is None: continue
            B=A.then(R)
            if B.n>len(g): continue
            if safe(B,g):
                T+=apply(B,g)
                for i in range(mm,j): w[i]=4
                w[j]={0:1,1:2,2:3,4:0,5:0}[w[j]]
                stats['macro']+=1; done=True; break
        if not done:
            if len(g)>3:
                EV.append((len(str(T))-1,)+min((max(g[i],g[i+1]),i,g[i],g[i+1]) for i in range(1,len(g)-2)))
            dt,res,toks,h=fallback(g,w); stats['fb']+=1
            if h: return T+dt,None,None,stats,True
            if res is None: raise Exception('unparsed tape %r'%(toks,))
            T+=dt; g[:],w[:]=res[0],res[1]
            if log: log(T,g,w)
    return T,g,w,stats,False


def blank_samples(N):
    """exact run from blank tape (run-length simulator only): every sample point as (step, (g, w)) or (step, None)"""
    r=RLE([],[],0); out=[]
    while r.t<N and not r.halt:
        r.step()
        if r.q==3 and r.R and r.R[-1][0][0]==1 and len(r.L)<=1 and all(all(b==0 for b in x[0]) for x in r.L):
            res,toks=from_rle(r); out.append((r.t,res))
    return out, r.halt

def standard(res):
    return res is not None and all(isinstance(x,int) for x in res[1][:-1]) and res[1][-1]=="1001"

def check(N):
    S,h=blank_samples(N)
    assert not h
    ref={t:(list(res[0]),list(res[1])) for t,res in S if res is not None}
    i=next(i for i,(t,res) in enumerate(S) if t>10**5 and standard(res))
    T,(g,w)=S[i]; g=list(g); w=list(w); n=0; last=S[-1][0]
    while True:
        T2,g2,w2,st,h=run(g[:],w[:],T,T+1)
        if h or T2>last: break
        assert T2 in ref and ref[T2]==(g2,w2), (T,T2)
        n+=1; T,g,w=T2,g2,w2
    print(json.dumps({"checked_to": last, "samples": len(S), "accelerated_moves_checked": n}))

def deep(E):
    S,_=blank_samples(2*10**5)
    T,(g,w)=next((t,res) for t,res in S if t>10**5 and standard(res)); g=list(g); w=list(w)
    N=10**E; t0=time.time(); target=10**10; tot={'macro':0,'fb':0}; walls_max=0
    while T<N:
        target=min(N,target*10**10)
        T,g,w,st,h=run(g,w,T,target)
        if h:
            print(json.dumps({"halted_at": str(T)})); return
        for k in tot: tot[k]+=st[k]
        print(len(str(T))-1, len(w), round(time.time()-t0), flush=True)
    print(json.dumps({"steps_digits": len(str(T)), "steps": str(T), "halted": False, "walls": len(w),
                      "accelerated_moves": tot['macro'], "exact_sweeps": tot['fb'], "seconds": round(time.time()-t0),
                      "first_gaps": [str(x) for x in g[:4]], "shapes": [x for x in w],
                      "pairs": pairs()}))

def pairs():
    """two mergers at once: over the exact sweeps after 10^20 steps, the adjacent pairs of gaps that were smallest
    together (both members small), the ten smallest by their larger member"""
    late=[e for e in EV if e[0]>=20]
    top=sorted(late,key=lambda e:e[1])[:10]
    return {"exact_sweeps_after_1e20": len(late),
            "closest": [{"exp": e[0], "index": e[2], "gaps": [str(e[3]), str(e[4])]} for e in top]}

if __name__=="__main__":
    if sys.argv[1]=="check": check(int(float(sys.argv[2])) if len(sys.argv)>2 else 3*10**8)
    else: deep(int(sys.argv[2]))
