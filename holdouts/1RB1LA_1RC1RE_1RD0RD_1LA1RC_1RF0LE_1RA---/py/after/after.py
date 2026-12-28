"""After the collapse at the left edge: follows the new counter until the head comes back over the string that stopped the sweep.

  python3 after.py 453893 300              the real row, up to the first string (80 s)
  python3 after.py 453137 300              the real row, up to the next string of this kind
  python3 after.py compare 454206 454188 454156   small rows, by jumps and cell by cell
  python3 after.py rows 60,240,960 60      small rows with one string K before each block of so many words, by jumps
                                           (and cell by cell if they are short): exit state, visits, stocks
  python3 after.py stocks 452211 200       the real row, up to a string about 100 digits out: the large stocks as they appear

The files <i>.txt hold the row next to the left edge as the simulator of lean/Chain.lean has it after i moves (dump.lean writes them):
`u n` and `w n` are runs of words, `l ...` are plain cells, nearest to the head first; the part right of it is left out.
The jumps are those of ../follow.py, with four more:
  fold      equal neighbouring pieces are kept as one repeated word
  glide     two runs change by fixed amounts per round while all else stays
  accel     a round that repeats three times with the same change of all counts is repeated as often as the counts allow
  packets   a round that also sends p packets into the counter on the left; the counter rule says how many rounds it answers
            (the counts inside the last string may change too; after 40 s without such a jump it looks for longer rounds)
The mark '#' stands at the right end of the region; the run stops when the head reads it.
"""
import os,subprocess,sys,tempfile,time
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,os.path.join(HERE,'..'))
from follow import *
def load(p):
    o=[]
    for l in open(p).read().split('\n')[1:]:
        a,b=l.split()
        o.append(('110101',int(b)) if a=='u' else ('11010101',int(b)) if a=='w' else (b,1))
    return [(W[::-1],c) for W,c in o[::-1]]


def pushL(S,W,c): fpush(S,W,c,1)
def pushR(S,W,c): fpush(S,W,c,0)
def fpush(S,W,c,left):
    if c<=0: return
    a=W[0]
    if len(W)>1 and W==a*len(W): c*=len(W); W=a
    if S and S[-1][0]==W: S[-1][1]+=c
    elif not S and W=='0': return
    else: S.append([W,c])
PF=[7]
def folds(S,left):
    """fold for a whole side"""
    o=[]
    for x in S:
        o.append(x); n=0
        while n!=len(o): n=len(o); fold(o,left)
    S[:]=o
def fold(S,left):
    n=len(S)
    for p in range(2,PF[0]):
        if n>p and len(S[-p-1][0])>1:
            # (word)^k followed by the p pieces of one more copy
            t=S[-p:]; w=''.join(x[0]*x[1] for x in (t if left else t[::-1])) if sum(len(x[0])*x[1] for x in t)==len(S[-p-1][0]) else None
            if w==S[-p-1][0]: del S[-p:]; S[-1][1]+=1; return
        if n>=3*p and S[-1]==S[-1-p] and S[-p:]==S[-2*p:-p]==S[-3*p:-2*p]:
            t=S[-p:]; l=sum(len(x[0])*x[1] for x in t)
            if l<=(48 if p<7 else 8000):
                w=''.join(x[0]*x[1] for x in (t if left else t[::-1])); del S[-3*p:]; S.append([w,3]); return
def step(s):
    d=s.d; F,B,l=(s.R,s.L,1) if d>0 else (s.L,s.R,0)
    W,c=F[-1] if F else ('0',1)
    r=cross(s.q,W,d); s.n+=1
    if r is None:
        if '#' in W: raise Crossed()
        raise Halt()
    V,q,far,n=r
    if far and q!=s.q and c>=40:
        for k in range(2,13):
            r=cross(s.q,W*k,d)
            if r is None or not r[2]: break
            if r[1]==s.q:
                m=c//k-1; F[-1][1]-=m*k; fpush(B,r[0],m,l); s.pos+=d*m*k*len(W); s.steps+=m*r[3]
                return
    if far:
        m=c if q==s.q else 1
        if F:
            if m==c: F.pop()
            else: F[-1][1]-=1
        fpush(B,V,m,l); s.pos+=d*m*len(W); s.steps+=m*n
        if len(B)>5: fold(B,l)
    else:
        if F:
            if c==1: F.pop()
            else: F[-1][1]-=1
        fpush(F,V,1,1-l); s.d=-d; s.steps+=n
        if len(F)>5: fold(F,1-l)
    s.q=q
    if s.pos<MN[0]:
        MN[0]=s.pos; MN.append((s.pos,'ABCDEF'[q],s.n))
Sim.step=step
class Crossed(Exception): pass
ACC=[0,0,0]; MN=[0]
def unf(S):
    o=[]
    for W,c in S:
        if len(W)*c<=600 and len(W)>1 and c>1:
            for _ in range(c): o.append([W,1])
        else: o.append([W,c])
    return o
def accel(s,K):
    """looks for a repeated round: same words, state and direction, counts changed by the same amounts three times"""
    words=lambda:(s.q,s.d,tuple(x[0] for x in s.L),tuple(x[0] for x in s.R))
    cnt=lambda:[x[1] for x in s.L]+[x[1] for x in s.R]
    a=(s.q,s.d,len(s.L),len(s.R)); w=words(); c0=cnt(); k=0; ACC[0]+=1; tries=0
    def run(k):
        for _ in range(k):
            if s.atgap() is not None: return False
            s.step()
        return True
    while k<K:
        if s.atgap() is not None: return
        s.step(); k+=1
        if (s.q,s.d,len(s.L),len(s.R))==a and words()==w:
            c1=cnt(); p1,n1=s.pos,s.steps
            de=[y-x for x,y in zip(c0,c1)]
            if not any(de): raise Exception('no change')
            if any(x and min(y,z)<30 for x,y,z in zip(de,c0,c1)): tries+=1;
            else:
                ok=True
                for _ in range(3):
                    c2=cnt(); p1,n1=s.pos,s.steps
                    if not run(k): return
                    if words()!=w or [y-x for x,y in zip(c2,cnt())]!=de: ok=False; break
                if ok:
                    c2=cnt(); m=min([(y-30)//-x for x,y in zip(de,c2) if x<0] or [0])
                    if m>0:
                        i=0
                        for S in (s.L,s.R):
                            for t in S: t[1]+=de[i]*m; i+=1
                        dp,dn=s.pos-p1,s.steps-n1
                        s.pos+=m*dp; s.steps+=m*dn; ACC[1]+=1; ACC[2]+=m*k
                        return True
                return
            if tries>3: return


PS=[0,0,0]
def jumpP(S,B,c):
    """c packets into the left side, which ends with the block B[-1]"""
    S=S[:];B=B[:]; n=c; k=len(S)-2; low=B[:]
    while k>=0 and n:
        kind=0 if k==0 else 1
        r=after(kind,S[k],n)
        if r is None: why[0]=('P string',k,len(S)); return None
        S[k]=r[0]; B[k]+=r[2]; low[k]+=r[5]
        if k: B[k-1]+=r[1]; low[k-1]+=r[4]
        if low[k]<N+2: why[0]=('P block',k,len(S)); return None
        n=r[3]; k-=1
    if k>=0 and low[k]<N+2: why[0]=('P block',k,len(S)); return None
    return S,B
def glide(s):
    def big(S):
        for k in range(len(S)-1,max(-1,len(S)-9),-1):
            if S[k][1]>=60: return k
    L,R=s.L,s.R; l=big(L); r=big(R)
    if l is None or r is None: return
    sig=lambda:(s.q,s.d,L[l][0],R[r][0],[tuple(x) for x in L[l+1:]],[tuple(x) for x in R[r+1:]])
    a=sig(); x,y=L[l][1],R[r][1]; p0,n0=s.pos,s.steps; el,er=L[l],R[r]
    for k in range(60):
        if s.atgap() is not None: return
        s.step()
        if len(L)<=l or len(R)<=r or L[l] is not el or R[r] is not er: return
        if (s.q,s.d)==a[:2] and sig()==a:
            u,v=el[1]-x,er[1]-y
            if u<0 or v<0:
                m=min((x-20)//-u if u<0 else 1<<9999,(y-20)//-v if v<0 else 1<<9999)
                if m>0: el[1]+=u*m; er[1]+=v*m; s.pos+=m*(s.pos-p0); s.steps+=m*(s.steps-n0)
            return
Sim.glide=glide
WC=Counter()
def why2(k): WC[k]+=1
def turns(s,K,sig=None):
    """goes on to the next turn from right to left (with this state and these words on the right)"""
    for i in range(K):
        if s.atgap() is not None: return False
        d=s.d; s.step()
        TC[0]+=1
        if TC[0]%37==0: s.glide()
        if d>0 and s.d<0 and (sig is None or (len(s.R)==len(sig[1]) and s.q==sig[0] and tuple(x[0] for x in s.R)==sig[1])): return True
    return False
TC=[0]
def left(s):
    try: S,B=segs([(W,c) for W,c in s.L])
    except Overlap: return None
    return (S,B) if B else None
def low(a): return size(a[0][:-1],a[1][:-1])
def canon(q):
    """the same tape cut into strings and blocks in the usual way"""
    try: return segs(tape(*q))
    except Overlap: return q
def packets(s):
    """rounds that send packets into the left side and otherwise change only counts on the right"""
    PS[0]+=1; n0=s.n; bst=None
    while s.n-n0<PW[0]:
        if not turns(s,3000): return why2(1)
        k=(len(s.R),-s.pos)
        if bst is None or k<bst[0]: bst=(k,(s.q,tuple(x[0] for x in s.R)))
    sig=bst[1]
    BIG=1000; H=[]; LK={}
    def pred(a,m,p):
        S,B=a; r=jumpP(S,B[:-1]+[B[-1]+BIG*p*m],p*m)
        return r and (r[0],r[1][:-1]+[r[1][-1]-BIG*p*m])
    def link(x,y):
        """p packets and j words between two turns; the counts in the last string may change too"""
        a,b=x[0],y[0]
        if a is None or b is None or len(a[0])!=len(b[0]) or a[0][-1][0]!=b[0][-1][0]: return None
        dl=tuple(v-u for u,v in zip(a[0][-1][1],b[0][-1][1]))
        ps=range(1,25)
        if any(dl):
            # everything but the last block and string grows with the packets
            lo,hi,z=0,PW[2],low(b)
            while hi-lo>1:
                m=(lo+hi)//2; q=pred(a,1,m)
                if q is None or low(q)>=z: hi=m
                else: lo=m
            ps=range(max(1,lo-20),lo+20)
            b=canon(b)
        for p in ps:
            q=pred(a,1,p)
            if q is None: return None
            if any(dl):
                if low(q)!=z: continue
                q=canon(q)
            if q[0][:-1]==b[0][:-1] and q[1][:-1]==b[1][:-1]: return p,q[1][-1]-b[1][-1],tuple(v-u for u,v in zip(x[1],y[1]))+dl
        return None
    w=None
    for h in range(PW[1]):
        if not turns(s,PW[0],sig): return why2(2)
        while True:
            key=[x[1] if x[1]<25 else -1 for x in s.R]
            if h==0 or key==key0: break
            if not turns(s,PW[0],sig): return why2(2)
        key0=key
        H.append((left(s),[x[1] for x in s.R]))
        w=None
        for b0 in range(min(3,len(H)-2)):
            x=link(H[b0],H[-1])
            if not x: continue
            for y in LK.setdefault(b0,[]):
                if all(u*x[0]==v*y[0] for u,v in zip((y[1],)+y[2],(x[1],)+x[2])) and x[0]%y[0]==0: w=y; break
            LK[b0].append(x)
            if w: break
        if w: break
    else: return why2(3)
    p,j,de=w; c,R2=H[-1]; dl=de[len(R2):]; de=de[:len(R2)]; E0=c[0][-1][1]
    if any(d and x<30 for d,x in zip(dl,E0)): return why2(11)
    if any(d and x<30 for d,x in zip(de,R2)): return why2(10)
    M=min([(x-30)//-d for d,x in zip(de+dl,[*R2,*E0]) if d<0] or [10**40])
    def ok(m):
        q=pred(c,m,p)
        if q is None: return None
        n=q[1][-1]-j*m
        if n<60 or c[1][-1]<60: return None
        return q[0][:-1]+[(q[0][-1][0],type(E0)(x+d*m for d,x in zip(dl,E0)))],q[1][:-1]+[n]
    lo=0; hi=1; best=None
    while hi<=M:
        q=ok(hi)
        if q is None: break
        lo,best=hi,q; hi*=2
    hi=min(hi,M+1)
    while hi-lo>1 and hi-lo>(0 if any(dl) else lo>>30):
        m=(lo+hi)//2; q=ok(m)
        if q is None: hi=m
        else: lo,best=m,q
    if lo<1: return why2(12)
    d0=size([*c[0]],c[1]); t=tape(*best); s.L=[]
    for W,k in t: push(s.L,W,k)
    s.pos+=size([*best[0]],best[1])-d0
    for x,d in zip(s.R,de): x[1]+=d*lo
    PS[1]+=1; PS[2]+=lo*p; LJ[0]=(p,j,lo,show(s.R[::-1][:4]))
    return True
PW=[4000,10,1000]; LJ=[None]

def e(n): n=int(n); return str(n) if n<10**8 else '~1e%d'%(len(str(n))-1)
def show(t,n=60): return ' '.join((W if len(W)<25 else W[:6]+'..%d'%len(W))+('' if c==1 else '^%s'%(c if c<10**7 else e(c))) for W,c in t[:n])
def collapse_start(p):
    """packets into the tape of state file p until one reaches the left edge; returns the state there"""
    T=load(p); Z=''.join(W for W,c in T[:2]).find('1'); r=Run(T+[('1011111111',1)],3,1,[]); s=r.s
    s.pos=sum(len(W)*c for W,c in T)+10; bp=[None]
    def log(r,z0,z,nt): bp[0]=s.pos
    r.log=log; c=0; MN[:]=[-1<<200]
    while s.pos>Z:
        z=s.atgap()
        if z is not None: r.ck(z)
        s.step(); c+=1
        if not c%32: s.glide()
        if not c%4096 and len(s.L)+len(s.R)>3000: s.L=refold(s.L,True); s.R=refold(s.R,False)
    B=bp[0]-6; k=7
    while k:
        W,c=s.R[0]
        if len(W)==1: x=min(k,c); s.R[0][1]-=x; k-=x
        else: s.R[0:1]=[[ch,1] for ch in W[::-1]]+([[W,c-1]] if c>1 else [])
        if s.R[0][1]==0: s.R.pop(0)
    s.R.insert(0,['#',1]); return r,B
def way_back(r,B,wall,verb=1):
    """from the left edge until the head leaves the region to the right; returns the state"""
    s=r.s; r.log=None; t0=time.time(); lt=0; na=0; bad=t0; c=h0=h1=0; MN[:]=[s.pos]; seen=1
    try:
      while time.time()-t0<wall:
        z=s.atgap()
        if z is not None:
            t1=r.trips
            s.L=unf(s.L); bad=time.time()
            r.ck(z)
            if verb and time.time()-lt>5:
                lt=time.time(); print('%.0f ck t=%s pos=%s gap=%s jump=%s blocks=%s left=%d why=%s'%(lt-t0,e(r.trips),e(s.pos),e(z),e(r.trips-t1),len(r.B) if hasattr(r,'B') else 0,len(s.R),why[0]),flush=True)
        if len(MN)>seen:
            if verb: print('   left edge',MN[seen:],'t=%.0f'%(time.time()-t0),'trips',e(r.trips),'R tokens',len(s.R),flush=True)
            seen=len(MN)
        s.step(); c+=1
        if not c%32: s.glide()
        if c>=na:
            g=packets(s); bad=time.time() if g else bad; g=accel(s,3000) or g; na=c+(0 if g else 6000)
            # no jump of this kind for a long time: look for longer rounds
            if time.time()-bad>40 and PF[0]==7: PF[0]=21; PW[:2]=120000,40; folds(s.L,1); folds(s.R,0)
            elif time.time()-bad<=40: PF[0]=7; PW[:2]=4000,10
        if not c%4096:
            h=len(s.L)+len(s.R)
            if h>h0+300: s.chew(); h=len(s.L)+len(s.R)
            if h>2*h1+2000:
                s.L=refold(s.L,True); s.R=refold(s.R,False); h=h1=len(s.L)+len(s.R)
            h0=h
    except Crossed: return 'ABCDEF'[s.q],s.pos-B,time.time()-t0
    except Halt: return 'HALT',s.pos,time.time()-t0
    return 'time',s.pos,wall
def compare(f):
    """a small version, by jumps and cell by cell (cells.c): the tape left behind must be the same"""
    p=os.path.join(HERE,f+'.txt'); c=''.join(W*c for W,c in load(p))+'1011111111'
    d=tempfile.mkdtemp(); x=os.path.join(d,'cells'); subprocess.run(['cc','-O3','-o',x,os.path.join(HERE,'cells.c')],check=True)
    open(os.path.join(d,'in'),'w').write(c)
    r,B=collapse_start(p); y=way_back(r,B,60,0); t=''.join(W*c for W,c in r.s.L).lstrip('0')
    o=subprocess.run([x,os.path.join(d,'in')],capture_output=True,text=True).stdout.split('\n'); u=o[2].lstrip('0')
    print(f,'jumps:',e(r.trips),'packets, out in',y[0],'| cells:',o[0]+',','out in',o[1],'|','same tape' if t.endswith(u) and o[1][0]==y[0] else 'DIFFERENT')
def stocks(S): return [int(x)+8 for (s,m),E in S for (j,p),x in zip(m,E) if p==8 and s[j-p:j] in '10101011'*2]
def model(ns,wall):
    """a row of blocks of ns words at the real left end, with a string K in front of each"""
    from collapse import cells,STRINGS
    T=load(os.path.join(HERE,'454206.txt')); K=cells(STRINGS['K'])+U+cells('a 1^6 a u 1^4'); c=''.join(W*k for W,k in T)+''.join(K+U*n for n in ns)
    d=tempfile.mkdtemp(); f=os.path.join(d,'row.txt'); open(f,'w').write('row\nl '+c[::-1])
    r,B=collapse_start(f); y=way_back(r,B,wall,0); S,_=segs([(W,k) for W,k in r.s.L])
    print(','.join(map(str,ns))+':',e(r.trips),'packets, region',e(B),'cells, out in',y[0],'after',len(MN)-1,'new leftmost cells, stocks',stocks(S),flush=True)
    if B<70000:
        t=''.join(W*k for W,k in r.s.L).lstrip('0'); x=os.path.join(d,'cells'); subprocess.run(['cc','-O3','-o',x,os.path.join(HERE,'cells.c')],check=True)
        open(os.path.join(d,'in'),'w').write(c+'1011111111'); o=subprocess.run([x,os.path.join(d,'in')],capture_output=True,text=True).stdout.split('\n'); u=o[2].lstrip('0')
        print('  cell by cell:',o[1],'|','same tape' if t.endswith(u) and o[1][0]==y[0] else 'DIFFERENT')
def watch(f,wall):
    r,B=collapse_start(os.path.join(HERE,f+'.txt')); ck=r.ck; old=[None]
    def ck2(z):
        ck(z); x=[k for k in stocks(getattr(r,'S',[])) if k>10**12]
        if x and x!=old[0]: old[0]=x; print(len(r.B),'blocks, stocks',*x,flush=True)
    r.ck=ck2; print(way_back(r,B,wall,0)[0],'new leftmost cells:',[p for p,_,_ in MN[1:20]])
if __name__=='__main__':
    a=sys.argv[1:]
    if a[0]=='compare':
        for f in a[1:]: compare(f)
    elif a[0]=='rows': model([int(x) for x in a[1].split(',')],float(a[2]))
    elif a[0]=='stocks': watch(a[1],float(a[2]))
    else:
        t0=time.time(); r,B=collapse_start(os.path.join(HERE,a[0]+'.txt')); print('collapse after',e(r.trips),'packets; region',e(B),'cells; %.0f s'%(time.time()-t0),flush=True)
        x=way_back(r,B,float(a[1])); print('head leaves the region in',x[0],'after %.0f s'%x[2],'| new leftmost cells:',[(p,q) for p,q,_ in MN[1:20]])
