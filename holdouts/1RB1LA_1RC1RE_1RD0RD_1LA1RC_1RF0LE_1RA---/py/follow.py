"""Follows the run on blank tape after a stopped collapse (start: gap.py) by jumps, up to and past its next collapse.

  python3 follow.py next           to the next collapse: trips, right end, blocks
  python3 follow.py check          jumps of random length against a plain run of 9*10^7 steps
  python3 follow.py rows N SEED    N small rows with the strings of the used-up row: collapse and way back against plain runs

Run-length simulator and jump follower for tapes made of long runs of ANY repeated word.
A tape side is a stack of [word, count]; the string between two blocks u^n is a finite machine that answers packets;
long repeats inside it are kept as a few copies and a count, and every use of that is checked with one copy more."""
import sys,time,random,ctypes,os,subprocess,tempfile
TM="1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---"
TT={(q,b):(t[0],1 if t[1]=='R' else -1,ord(t[2])-65) for q,p in enumerate(TM.split('_')) for b,t in (('0',p[:3]),('1',p[3:])) if t[0]!='-'}
U='101011'; PK='1000111110'; N=12
class Halt(Exception): pass
class Overlap(Exception): pass
# ---------------------------------------------------------------- simulator
_x={}
def cross(q,W,d):
    """head enters W in state q moving d: (new word, state, True if it leaves on the far side, steps)"""
    k=(q,W,d)
    if k in _x: return _x[k]
    t=list(W); i=0 if d>0 else len(t)-1; n=0; q0=q
    while 0<=i<len(t):
        r=TT.get((q,t[i]))
        if r is None: _x[k]=None; return None
        t[i]=r[0]; i+=r[1]; q=r[2]; n+=1
        if n>10**6: raise Exception('loop')
    far=(i<0)==(d<0); _x[k]=(''.join(t),q,far,n)
    if len(_x)>2*10**6: _x.clear()
    return _x.get(k,(''.join(t),q,far,n))
def push(S,W,c):
    if c<=0: return
    a=W[0]
    if len(W)>1 and W==a*len(W): c*=len(W); W=a
    if S and S[-1][0]==W: S[-1][1]+=c
    elif not S and W=='0': return
    else: S.append([W,c])
class Sim:
    def __init__(s,L,R,q,d,pos=0):
        """L, R: lists of (word,count) left to right"""
        s.L=[];s.R=[]
        for W,c in L: push(s.L,W,c)
        for W,c in R[::-1]: push(s.R,W,c)
        s.q=q; s.d=d; s.pos=pos; s.steps=0; s.n=0
    def step(s):
        """pos = number of the cell boundary the head stands at"""
        d=s.d; F,B=(s.R,s.L) if d>0 else (s.L,s.R)
        W,c=F[-1] if F else ('0',1)
        r=cross(s.q,W,d); s.n+=1
        if r is None: raise Halt()
        V,q,far,n=r
        if far and q!=s.q and c>=40:
            # the state comes back only after k words: cross k words at a time
            for k in range(2,13):
                r=cross(s.q,W*k,d)
                if r is None or not r[2]: break
                if r[1]==s.q:
                    m=c//k-1; F[-1][1]-=m*k; push(B,r[0],m); s.pos+=d*m*k*len(W); s.steps+=m*r[3]
                    return
        if far:
            m=c if q==s.q else 1
            if F:
                if m==c: F.pop()
                else: F[-1][1]-=1
            push(B,V,m); s.pos+=d*m*len(W); s.steps+=m*n
        else:
            if F:
                if c==1: F.pop()
                else: F[-1][1]-=1
            push(F,V,1); s.d=-d; s.steps+=n
        s.q=q
    def glide(s):
        """if the next few steps only move words from one top run to the other, do them all at once"""
        def big(S):
            for k in range(len(S)-1,max(-1,len(S)-4),-1):
                if S[k][1]>=8: return k
        L,R=s.L,s.R; l=big(L); r=big(R)
        if l is None or r is None or max(L[l][1],R[r][1])<40: return
        sig=lambda:(s.q,s.d,L[l][0],R[r][0],[tuple(x) for x in L[l+1:]],[tuple(x) for x in R[r+1:]])
        a=sig(); x,y=L[l][1],R[r][1]; p0,n0=s.pos,s.steps; el,er=L[l],R[r]
        for k in range(14):
            if s.atgap() is not None: return
            s.step()
            if len(L)<=l or len(R)<=r or L[l] is not el or R[r] is not er: return
            if (s.q,s.d)==a[:2] and sig()==a:
                u,v=el[1]-x,er[1]-y
                if u<0 or v<0:
                    m=min((x-20)//-u if u<0 else 1<<9999,(y-20)//-v if v<0 else 1<<9999)
                    if m>0: el[1]+=u*m; er[1]+=v*m; s.pos+=m*(s.pos-p0); s.steps+=m*(s.steps-n0)
                return
    def chew(s):
        """a long run near the head is eaten word by word and leaves the same small pieces on the other side each time:
        one round that touches only the pieces next to the head repeats as long as the run lasts"""
        for E,G in ((s.L,s.R),(s.R,s.L)):
            l=None
            for k in range(len(E)-1,max(-1,len(E)-9),-1):
                if E[k][1]>=100: l=k; break
            if l is None: continue
            el=E[l]; top=lambda:(s.q,s.d,[tuple(x) for x in E[l+1:]])
            a=top(); c0=el[1]; g0=len(G); G0=[tuple(x) for x in G[-60:]]; lo=g0; p0,n0,k0=s.pos,s.steps,s.n
            for k in range(1500):
                if s.atgap() is not None: return
                s.step(); lo=min(lo,len(G))
                if len(E)<=l or E[l] is not el or g0-lo>50: break
                if (s.q,s.d)==a[:2] and el[1]<c0 and top()==a:
                    t=g0-lo+1
                    if t>g0 or len(G)-t<lo-1: break
                    T=[tuple(x) for x in G[len(G)-t:]]
                    if T!=G0[-t:]: continue
                    P=G[g0-t:len(G)-t]; u=c0-el[1]; m=(el[1]-40)//u
                    if m<2 or not P: break
                    w=''.join(W*c for W,c in (P if G is s.L else P[::-1]))
                    if len(w)>4000: break
                    G[g0-t:len(G)-t]=[[w,m+1]]; el[1]-=u*m; s.pos+=m*(s.pos-p0); s.steps+=m*(s.steps-n0)
                    return True
    def last(s,n):
        o=''; 
        for W,c in s.L[::-1]:
            o=W*min(c,n//len(W)+1)+o
            if len(o)>=n: break
        return o[-n:]
    def atgap(s,G=600):
        """None, or the number of zeros right of the head (-1: blank) when a checkpoint is due here"""
        if s.d<0 or s.q!=3: return None
        if s.R and (s.R[-1][0]!='0' or s.R[-1][1]<G): return None
        if s.last(9)!='011111111': return None
        return s.R[-1][1] if s.R else -1
# ---------------------------------------------------------------- repeats
REG=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','regular'); TMP=tempfile.mkdtemp()
def cc(name,*fl):
    o=os.path.join(TMP,name); subprocess.run(['gcc','-O3',*fl,'-o',o,os.path.join(REG,name+'.c')],check=True); return o
_C=ctypes.CDLL(cc('packet','-shared','-fPIC'))
PMAX=130
def m0(p): return 8 if p>=6 else -(-48//p)
_o3=(ctypes.c_int*30000)()
def runs(s):
    """maximal repeats [i,j) with period p and at least 60 copies, smallest period first, disjoint"""
    n=_C.reps(s.encode(),len(s),PMAX,_o3,10000); out=[]
    for k in range(n):
        i,j,p=_o3[3*k:3*k+3]
        if fits(i,j,p,out): out.append((i,j,p))
    return sorted(out,key=lambda x:x[1])
def fits(i,j,p,out):
    """neighbours may overlap a little: the one that ends first keeps the common cells"""
    for a,b,q in out:
        if b==j: return False
        if b<j: 
            if j-max(i,b)<12*p: return False
        elif a<j and b-j<max(m0(q)-1,(b-a)//q*3//4)*q: return False
    return True
def back(s,j,p):
    """start of the maximal repeat with period p that ends at j"""
    i=j-p
    while i>0 and s[i-1]==s[i-1+p]: i-=1
    return i
def norm(s,marks):
    """marks: list of (j,p,src,mult,add): the repeat ending at j has more copies; bring every repeat to m0 copies; find new ones"""
    ms=sorted(marks)
    for i,j,p in runs(s):
        if fits(i,j,p,[(back(s,x[0],x[1]),x[0],x[1]) for x in ms]): ms.append((j,p,None,0,0))
    ms.sort(); out=[]; o=''; at=0
    for j,p,src,mu,ad in ms:
        i=back(s,j,p); m=(j-i)//p; M=m0(p)
        if i<at: 
            i=at; m=(j-i)//p
            if m<1: return None
        x=i+p*0
        w=s[i:i+p]; o+=s[at:i]+w*M; r=(j-i)-m*p; o+=s[j-r:j]; at=j
        out.append((len(o),p,src,mu,ad+m-M))
    o+=s[at:]
    return o,out
# ---------------------------------------------------------------- the strings as machines
def run(t,i,q,left,ck=False):
    b=ctypes.create_string_buffer(''.join(t).encode(),len(t)+64); n=ctypes.c_int(len(t))
    p=_C.go(b,ctypes.byref(n),i,q,int(left),int(ck))
    return None if p<0 else (b.raw[4*p:n.value].decode(),p)
def raw(kind,s):
    """(string, dl, dr, packets passed on) or None"""
    if kind==0:
        t=[*'0'*600+s+U*N+PK]; r=run(t,len(t)-10,4,0)
        if not r: return None
        o=r[0]
        if o.find('1')!=600+s.find('1'): return None     # the left end moved
        o=o[600+s.find('1'):]; e=len(o); nr=0
        while o[e-6:e]==U: e-=6; nr+=1
        return o[:e],0,nr-N-1,0
    if kind==1:
        t=[*U*N+s+U*N+PK]; r=run(t,len(t)-10,4,1)
        if not r: return None
        o=r[0]; nl=0
        while o.startswith(U,6*nl): nl+=1
        o=o[6*nl:]; e=len(o); nr=0
        if not o: return None
        while o[e-6:e]==U: e-=6; nr+=1
        return o[:e],nl-N,nr-N-1,r[1]
    t=[*U*N+s+'1'+'0'*400]; r=run(t,len(U*N+s)-1,0,1,True)
    if not r: return None
    o=r[0]; nl=0
    while o.startswith(U,6*nl): nl+=1
    return o[6*nl:],nl-N,0,r[1]
memo={}; bad=[None]; used=[0]
def ins(s,j,p): 
    return s[:j]+s[j-p:j]+s[j:]
def step(kind,st):
    """st=(string, ((j,p),...)); -> (new st, dl, dr, passed, [(src,mult,add),...]) or None"""
    k=(kind,st)
    if k in memo: return memo[k]
    used[0]+=len(st[0])+200
    if used[0]>4*10**8: used[0]=0; memo.clear(); orb.clear()
    memo[k]=None; s,marks=st; r=raw(kind,s)
    if r is None: return None
    o,dl,dr,ps=r; new=[]
    for n,(j,p) in enumerate(marks):
        r2=raw(kind,ins(s,j,p))
        if r2 is None or r2[1:]!=r[1:] or len(r2[0])!=len(o)+p: return None
        o2=r2[0]; c=0; m=min(len(o),len(o2))
        lo,hi=0,m
        while lo<hi:
            mid=(lo+hi+1)//2
            if o[:mid]==o2[:mid]: lo=mid
            else: hi=mid-1
        c=lo
        if o2[c+p:]!=o[c:] or c<p: bad[0]=('not one copy',k,j,p); return None
        if (c-back(o,c,p))<3*p: bad[0]=('short',k,j,p); return None
        new.append((c,p,n,1,0))
    if len({x[0] for x in new})!=len(new): bad[0]=('same end',k); return None
    z=norm(o,new)
    if z is None: bad[0]=('norm',k); return None
    o,new=z
    memo[k]=((o,tuple((x[0],x[1]) for x in new)),dl,dr,ps,[(x[2],x[3],x[4]) for x in new])
    return memo[k]
MINB=24; CAP=600; orb={}
def comp(m,f):
    """affine maps: m from the start, then f"""
    return [((m[a][0],m[a][1]*u,m[a][2]*u+ad) if a is not None else (None,0,ad)) for a,u,ad in f]
def orbit(kind,st,need):
    k=(kind,st); o=orb.get(k)
    if o is None: o=orb[k]=[[st],[(0,0,0,0,0)],[[(i,1,0) for i in range(len(st[1]))]],{st:0},None,'more',[None]]
    S,cu,af,seen,_,_e,fs=o
    while o[5]=='more' and len(S)-1<need:
        r=step(kind,S[-1])
        if r is None: o[5]='fail'; break
        c=cu[-1]; S.append(r[0]); cu.append((c[0]+r[1],c[1]+r[2],c[2]+r[3],c[3]+min(0,r[1]),c[4]+min(0,r[2]))); af.append(comp(af[-1],r[4])); fs.append(r[4])
        if r[0] in seen:
            a=seen[r[0]]; g=[(i,1,0) for i in range(len(r[0][1]))]
            for f in fs[a+1:]: g=comp(g,f)
            if all(x[0]==i and x[1]==1 for i,x in enumerate(g)): o[4]=(a,[x[2] for x in g]); o[5]='loop'
            else: o[5]='cap'
        else:
            seen[r[0]]=len(S)-1
            # a block u^n that has grown inside the string becomes a level of its own at the next reading of the tape
            if len(S)>CAP or (U*MINB in r[0][0]) or any(p==6 and (U*3).find(r[0][0][j-6:j])>=0 for j,p in r[0][1]): o[5]='cap'
    return o
def app(E,m): return [(E[a]*u if a is not None else 0)+ad for a,u,ad in m]
def spell(seg):
    """a repeat with fewer than 4 copies more is written out"""
    (s,marks),E=seg
    if all(x>=40 for x in E): return seg
    ms=[]; E2=[]; add=0
    for (j,p),x in zip(marks,E):
        j+=add
        if x<40: s=s[:j]+s[j-p:j]*x+s[j:]; add+=p*x
        else: ms.append((j,p)); E2.append(x)
    return (s,tuple(ms)),E2
def after(kind,seg,n):
    seg=spell(seg); st,E=seg; o=orbit(kind,st,min(n,CAP+2)); m=len(o[0])-1
    if n<=m: F=app(E,o[2][n]); return None if any(x<0 for x in F) else ((o[0][n],F),)+o[1][n]
    if o[5]!='loop': return None
    a,de=o[4]; per=m-a; q,r=divmod(n-a,per); A=o[1][a]; B=o[1][m]; C=o[1][a+r]
    F0=app(E,o[2][a]); F=app([x+q*y for x,y in zip(F0,de)],rel(o,a,a+r))
    if any(x<2 for x in F0 if any(y<0 for y in de)) or any(x<0 for x in F) or any(x+q*y<4 for x,y in zip(F0,de) if y<0): return None
    return ((o[0][a+r],F),)+tuple(C[j]+q*(B[j]-A[j]) for j in range(5))
def rel(o,a,b):
    g=[(i,1,0) for i in range(len(o[0][a][1]))]
    for f in o[6][a+1:b+1]: g=comp(g,f)
    return g
# ---------------------------------------------------------------- tape <-> strings and blocks
MINB=24; LIT=3000
def join(side):
    """[(word,count)] left to right -> alternating literals and long runs"""
    out=['']
    for W,c in side:
        if len(W)*c<=LIT: out[-1]+=W*c
        else: out+= [(W,c),'']
    return out
def segs(L):
    """left side -> strings with their repeats, blocks"""
    J=join(L); S=[]; B=[]; cur=''; marks=[]
    def lit(t):
        nonlocal cur
        cur+=t
    items=[]
    # blocks u inside literals
    for x in J:
        if isinstance(x,str):
            p=0
            while True:
                i=x.find(U*MINB,p)
                if i<0: items.append(x[p:]); break
                j=i
                while x.startswith(U,j): j+=6
                items.append(x[p:i]); items.append((U,(j-i)//6)); p=j
        else:
            W,c=x
            if len(W)==6*(len(W)//6) and W in (U*20)[:len(W)+6]:
                k=(U*20).find(W); c*=len(W)//6      # rotated by k cells: W = U shifted
                if k: items+= [U[k:],(U,c-1),U[:k]]
                else: items.append((U,c))
            elif len(W)%2==0 and W==W[:2]*(len(W)//2): items.append((W[:2],c*(len(W)//2)))
            else: items.append((W,c))
    # merge
    it=['']
    for x in items:
        if isinstance(x,str):
            if isinstance(it[-1],str): it[-1]+=x
            else:
                W,c=it[-1]
                if W==U:
                    while x.startswith(U): x=x[6:]; c+=1
                    it[-1]=(W,c)
                it.append(x)
        else:
            W,c=x
            if W==U:
                if isinstance(it[-1],str):
                    while it[-1].endswith(U): it[-1]=it[-1][:-6]; c+=1
                    if it[-1]=='' and len(it)>1 and isinstance(it[-2],tuple) and it[-2][0]==U: it.pop(); it[-1]=(U,it[-1][1]+c)
                    else: it.append((U,c))
                elif it[-1][0]==U: it[-1]=(U,it[-1][1]+c)
                else: it.append((U,c))
            elif isinstance(it[-1],tuple) and it[-1][0]==W: it[-1]=(W,it[-1][1]+c)
            else: it.append((W,c))
    def close():
        nonlocal cur,marks
        s=cur; ms=[]; 
        for n,(e,p,E) in enumerate(marks):
            j=e; end=len(s)
            # not over the next repeat: only a few of its copies stand in s
            if n+1<len(marks) and p>m0(marks[n+1][1])*marks[n+1][1]: end=max(e,marks[n+1][0]-(m0(marks[n+1][1])-1)*marks[n+1][1])
            while j<end and s[j]==s[j-p]: j+=1
            ms.append((j,p,None,0,E))
        # two runs that turn out to be one
        one={}
        for j,p,x,y,E in ms: one[j,p]=one.get((j,p),0)+E
        ms=[(j,p,None,0,E) for (j,p),E in one.items()]
        z=norm(s,ms) if len({x[0] for x in ms})==len(ms) else None
        if z is None: raise Overlap()
        o,new=z; S.append(((o,tuple((x[0],x[1]) for x in new)),[x[4] for x in new])); cur=''; marks=[]
    for x in it:
        if isinstance(x,str): cur+=x
        elif x[0]==U and x[1]>=MINB: close(); B.append(x[1])
        else:
            W,c=x; p=len(W); M=m0(p)
            if c<=M: cur+=W*c
            else: cur+=W*M; marks.append((len(cur),p,c-M))
    close(); return S,B
def segruns(seg):
    (s,marks),E=seg; out=[]; at=0
    for (j,p),e in zip(marks,E):
        i=back(s,j,p); i=max(i,at); m=(j-i)//p
        out+= [(s[at:i],1),(s[i:i+p],m+e)]; at=i+m*p
    out.append((s[at:],1)); return [x for x in out if x[0] and x[1]]
def tape(S,B):
    o=segruns(S[0])
    for b,s in zip(B,S[1:]): o.append((U,b)); o+=segruns(s)
    # literals in pieces of at most 24 cells
    out=[]
    for W,c in o:
        if c==1 and len(W)>24: out+=[(W[i:i+24],1) for i in range(0,len(W),24)]
        else: out.append((W,c))
    return out
def refold(S,left):
    """write a stack again with its repeats found and its literals in pieces of 24 cells"""
    L=S if left else S[::-1]; out=[]; buf=[]
    def flush():
        s=''.join(buf); buf.clear(); at=0
        def lit(x): out.extend((x[i:i+24],1) for i in range(0,len(x),24))
        for i,j,p in runs(s):
            i=max(i,at); m=(j-i)//p
            if m<20: continue
            lit(s[at:i]); out.append((s[i:i+p],m)); at=i+m*p
        lit(s[at:])
    for W,c in L:
        if len(W)*c<=LIT: buf.append(W*c)
        else: flush(); out.append((W,c))
    flush(); N=[]
    for W,c in (out if left else out[::-1]): push(N,W,c)
    return N
def seglen(seg): return len(seg[0][0])+sum(p*e for (j,p),e in zip(seg[0][1],seg[1]))
def size(S,B): return sum(map(seglen,S))+6*sum(B)
why=[None]
def jump(S,B,c):
    S=S[:];B=B[:]; n=c; k=len(S)-1; low=B[:]
    while k>=0 and n:
        kind=2 if k==len(S)-1 else (0 if k==0 else 1)
        r=after(kind,S[k],n) if len(S)>1 else None
        if r is None: why[0]=('string',k,len(S)); return None
        S[k]=r[0]
        if k<len(B): B[k]+=r[2]; low[k]+=r[5]
        if k: B[k-1]+=r[1]; low[k-1]+=r[4]
        if k<len(B) and low[k]<N+2: why[0]=('block',k,len(S)); return None
        n=r[3]; k-=1
    if k>=0 and k<len(B) and low[k]<N+2: why[0]=('block',k,len(S)); return None
    return S,B
def best(S,B,mx=None):
    r=jump(S,B,1)
    if r is None: return 0,None
    if mx is not None:
        q=jump(S,B,mx)
        if q: return mx,q
    lo=1; hi=2
    while True:
        if mx is not None and hi>=mx: hi=mx; break
        q=jump(S,B,hi)
        if q is None: break
        lo,r=hi,q; hi*=4
        if hi>10**600: return lo,r
    w=why[0]
    while hi-lo>1 and hi-lo>lo>>40:
        m=(lo+hi)//2; q=jump(S,B,m)
        if q is None: hi=m; w=why[0]
        else: lo,r=m,q
    why[0]=w; return lo,r
def e(n): n=int(n); return str(n) if n<10**8 else '~1e%d'%(len(str(n))-1)
# ---------------------------------------------------------------- follower
class Run:
    def __init__(r,L,q=0,d=-1,R=(('1',1),),log=None):
        r.s=Sim(L,list(R),q,d); r.trips=r.blank=r.jumps=0; r.log=log; r.maxblank=None; r.gap=0
    def ck(r,z):
        """checkpoint: z zeros to the right (-1 blank)"""
        s=r.s; r.trips+=1; r.blank+=z<0; nt=0; p0=s.pos; z0=z; why[0]=None
        try: S,B=segs([(W,c) for W,c in s.L])
        except Overlap: S=None                  # two repeats that cannot be told apart: no jump here, plain steps
        while S:
            mx=None if z<0 else (z-400)//4
            if z<0 and r.maxblank is not None: mx=r.maxblank-r.blank
            if mx is not None and mx<1: break
            n,q=best(S,B,mx)
            if not n: break
            d=size(*q)-size(S,B)
            if z>=0:
                if z-d<200: break
                z-=d
            S,B=q; s.pos+=d; nt+=n; r.trips+=n; r.jumps+=1
            if z<0: r.blank+=n
            try: S,B=segs(tape(S,B))
            except Overlap: break
        if S:
            t=tape(S,B); s.L=[]
            for W,c in t: push(s.L,W,c)
        if z>=0:
            s.R.pop()
            if z>1: s.R.append(['0',z-1])
        push(s.R,'1',1); s.q=0; s.d=-1
        if S: r.S,r.B=S,B
        if r.log: r.log(r,z0,z,nt)
    def go(r,wall,stop=lambda r:False):
        t0=time.time(); r.t0=t0; s=r.s; c=0; h0=0; h1=0
        while True:
            z=s.atgap()
            if z is not None:
                r.ck(z)
                if stop(r): return 'stop'
            s.step(); c+=1
            if not c%32: s.glide()
            if not c%4096:
                h=len(s.L)+len(s.R)
                if h>h0+300: s.chew(); h=len(s.L)+len(s.R)
                if h>2*h1+2000:
                    s.L=refold(s.L,True); s.R=refold(s.R,False); h=h1=len(s.L)+len(s.R)
                h0=h
            if not c%1000 and time.time()-t0>wall: return 'time'
WORD={'u':U,'a':'10','1':'1','0':'0','w':'10101011'}
def cells(t):
    o=''
    for x in t.split():
        k,_,c=x.partition('^'); o+=WORD[k]*int(c or 1)
    return o
X='1^3 a 1^6 a^2 u 1^4 a u 1^4 a^7 u 1^10 a^2 u 1^10 u 1^4'
def start(log=None): return Run([(cells(X),1)],4,1,[(c,1) for c in '1'+'0'*9+'1111100000111110000011111'+'11'],log)

def last_row():
    """the run up to the trip that starts the next collapse: (trips, right end, strings, blocks) of the last blank trip"""
    h=[]
    def log(r,z0,z,nt): h.append((r.trips,r.s.pos,r.S,r.B))
    r=start(log); r.go(600,lambda r:r.trips>700 and r.s.pos<h[-2][1]//2); return h[-2]
def check(seed):
    """jumps cut at random lengths; every tape written by them is looked up in a plain run"""
    global best
    b0=best; rng=random.Random(seed); rec={}
    def cut(S,B,mx=None):
        n,q=b0(S,B,mx)
        if n>1: n=rng.randrange(1,min(n,rng.choice([1,7,50,400,3000,20000]))+1); q=jump(S,B,n)
        return n,q
    def log(r,z0,z,nt):
        if z<0: rec[r.s.pos]=''.join(W*c for W,c in r.s.L)
    best=cut; r=start(log); r.go(600,lambda r:r.trips>45000); best=b0
    O=400+len(cells(X)); t=[*'0'*400+cells(X)+'1'+'0'*9+'1111100000111110000011111'+'11'+'0'*400000]; i=O; q=4; hi=max(k for k,x in enumerate(t) if x=='1'); n=ok=0
    for k in range(9*10**7):
        y=t[i]
        if q==3 and y=='0' and i==hi+1 and i-O in rec and t[i-9:i]==[*'011111111']:
            n+=1; ok+=''.join(t[:i]).lstrip('0')==rec[i-O].lstrip('0')
        a=TT[q,y]; t[i]=a[0]
        if i>hi and a[0]=='1': hi=i
        i+=a[1]; q=a[2]
    print(f'{ok} of {n} tapes agree with the plain run ({r.jumps} jumps, {len(rec)} tapes written)')
def rows(N,seed):
    _,_,S,_=last_row(); rng=random.Random(seed); plain=cc('plain'); ok=slow=0; f=os.path.join(TMP,'row')
    for _ in range(N):
        lo,hi=rng.choice([(30,90),(100,1500),(1000,6000)]); k=rng.randrange(3,len(S)); S2=S[:k]+[S[-1]]; B2=[rng.randrange(lo,hi) for _ in range(k)]
        L=tape(S2,B2); c=''.join(W*n for W,n in L); r=Run(L); r.maxblank=rng.choice([3,10,60,300]); 
        if r.go(40,lambda r:r.blank>=r.maxblank)!='stop': slow+=1; continue
        o=''.join(W*n for W,n in r.s.L).lstrip('0')+'1'; open(f,'w').write(f'{len(c)-1} 0 {c}1\n')
        p=subprocess.run([plain,f,str(2*10**10),str(len(o))],capture_output=True,text=True).stdout.split(); h=1469598103934665603
        for x in o: h=((h^int(x))*1099511628211)&(2**64-1)
        good=len(p)==7 and int(p[6])==h and int(p[2])==r.s.pos+len(c)-1; ok+=good
        if not good: print('differs',k,B2,p,r.s.pos+len(c))
    print(f'{ok} of {N-slow} rows agree with the plain run; {slow} more not finished in 40 s')
if __name__=='__main__':
    a=sys.argv[1:]
    if a[0]=='next':
        t,p,S,B=last_row(); print(f'the next collapse comes when the right end is {p} cells out (trip {t}); {len(B)} blocks, {sum(B)} words, the last {B[-1]}')
    elif a[0]=='check': check(int(a[1]) if a[1:] else 1)
    else: rows(int(a[1]),int(a[2]))
