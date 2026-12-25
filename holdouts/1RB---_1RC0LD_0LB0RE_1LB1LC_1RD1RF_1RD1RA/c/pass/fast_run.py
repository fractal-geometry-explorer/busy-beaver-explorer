#!/usr/bin/env python3
"""fast_run: exact accelerated run of 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA, pass by pass, with counts of any size.
The tape is kept as blocks w^n. The head crosses a block in one go; a loop of rounds inside a pass is skipped when the same words come
back twice with the same change of the counts, for as long as every shrinking count stays above a margin; so are the main loops of
5 to 8 passes. The skipping rule is not proved; `test` and `plain` compare it with a plain simulator.
  fast_run.py run SECONDS [LOG]        from blank tape: how many ordinary blocks the left-end tapes have, births, unsafe births, halts
  fast_run.py random SECONDS SEED D    the same from 0 a^x 0 a b^y a^z 0 a b^c 1 with random counts of about D digits
  fast_run.py test N SEED              N random standard tapes, 1 to 6 passes, against a plain simulator
  fast_run.py plain [STEPS]            the run from blank tape against ../fourones/one_step (built as ./one_step)
  fast_run.py rule N                   the step that adds a block, on N tapes with counts of up to 25 digits"""
import collections, random, re, subprocess, sys, time
T={'A0':('1',1,'B'),'A1':None,'B0':('1',1,'C'),'B1':('0',-1,'D'),'C0':('0',-1,'B'),'C1':('0',1,'E'),'D0':('1',-1,'B'),'D1':('1',-1,'C'),'E0':('1',1,'D'),'E1':('1',1,'F'),'F0':('1',1,'D'),'F1':('1',1,'A')}
MARGIN=16      # a loop is only skipped while every count that shrinks stays above this
class Halt(Exception): pass
_x={}
def cross(q,d,w):
    """w far->near on the side the head runs into; the head leaves on the far side in state q again: returns the new word (far->near of the other side)"""
    k=(q,d,w)
    if k not in _x:
        cells=list(w[::-1]); i=0; s=q; r=None      # cells[0] is met first
        for _ in range(60):
            if i<0: break
            if i>=len(w): r=''.join(cells) if s==q else None; break
            t=T[s+cells[i]]
            if t is None: break
            cells[i]=t[0]; s=t[2]; i+=t[1]*d
        _x[k]=r
    return _x[k]
# the two sides are stacks of [word, count], the end nearest to the head last; words are written from far to near
def push(S,w,n):
    """put w^n (far->near) on top of S and tidy up"""
    if n==0: return
    if len(w)==1:
        if S and S[-1][0]==w and S[-1][1]>=4: S[-1][1]+=n; return
        if n>=4:
            while S and S[-1]==[w,1]: S.pop(); n+=1
            S.append([w,n]); return
        for _ in range(n): S.append([w,1]); tidy(S)
        return
    # rotate x (y x)^n -> (x y)^n x ; join equal blocks
    if S and S[-1][1]==1 and len(S[-1][0])==1 and S[-1][0]==w[-1]:
        x=S.pop()[0]; push(S,x+w[:-1],n); push(S,x,1); return
    if S and S[-1][0]==w: S[-1][1]+=n; return
    L=len(w)
    while len(S)>=L and all(e[1]==1 and len(e[0])==1 for e in S[-L:]) and ''.join(e[0] for e in S[-L:])==w: del S[-L:]; n+=1
    if S and S[-1][0]==w: S[-1][1]+=n; return
    if S and S[-1][1]==1 and len(S[-1][0])==1 and S[-1][0]==w[-1]: push(S,w,n); return
    S.append([w,n])
def tidy(S):
    t=''
    for e in reversed(S):
        if e[1]!=1 or len(e[0])!=1 or len(t)>=6: break
        t=e[0]+t
    c=len(t)
    if c>=4 and t[-4:] in('1111','0000'): del S[-4:]; push(S,t[-1],4); return
    for L in(2,3):
        if c>=L and len(S)>L and S[-L-1][0]==t[-L:]: del S[-L:]; S[-1][1]+=1; return
        if c>=2*L and t[-L:]==t[-2*L:-L] and len(set(t[-L:]))>1: w=t[-L:]; del S[-2*L:]; push(S,w,2); return
def pop(S):
    if not S: return '0'
    w,n=S[-1]
    if len(w)==1:
        if n==1: S.pop()
        elif n==4: S.pop(); S.extend([w,1] for _ in range(3))
        else: S[-1][1]-=1
        return w
    if n<=2:
        S.pop()
        if n==2:
            for c in w: S.append([c,1])
    else: S[-1][1]-=1
    for c in w[:-1]: S.append([c,1])
    return w[-1]
def blank(S): return all('1' not in w for w,_ in S)
def sig(L,R): return tuple(w for w,_ in L),tuple(w for w,_ in R)
def cnt(L,R): return [n for _,n in L]+[n for _,n in R]
def near(S,k):
    """the k cells of S nearest to the head, nearest first"""
    o=''
    for w,n in reversed(S):
        o+=w[::-1]*min(n,k)
        if len(o)>=k: break
    return (o+'0'*k)[:k]
def cut(S,k):
    """S without its k nearest cells"""
    S=[list(e) for e in S]
    for _ in range(k): pop(S)
    return S
class M:
    def __init__(s,right=None):
        s.L=[];s.R=[];s.q='A';s.d=1;s.ops=0;s.birth=0;s.unsafe=0
        if right is not None:
            s.q='B'
            for w,n in reversed(right): push(s.R,w[::-1],n)
        s.first=right is not None
    def one_pass(s,lim=10**7):
        """to the next left-end event (B about to read a 0 with only blanks on the left)"""
        L,R=s.L,s.R; seen={}; fresh=True
        while 1:
            s.ops+=1; lim-=1
            if lim<0: raise RuntimeError('budget')
            A,B=(R,L) if s.d==1 else (L,R)
            if A and (len(A[-1][0])>1 or A[-1][1]>=4):
                w,n=A[-1]; r=cross(s.q,s.d,w)
                if r is not None: A.pop(); push(B,r,n); continue
            # left-end event: B reads 0 and every cell on the left is 0
            c=pop(A)
            if s.q=='B' and c=='0' and not fresh and blank(L):
                L.clear(); push(R,'0',1); s.d=1; return
            if s.q=='D' and c=='0' and near(R,2)=='11':
                s.birth+=1
                if near(L,9)!='110101001' or not blank(cut(L,9)): s.unsafe+=1
            t=T[s.q+c]; 
            if t is None: raise Halt()
            fresh=False; w,m,q=t; s.q=q
            if m==s.d: push(B,w,1)
            else:
                push(A,w,1); s.d=m
                if m==1:                       # a turn at the left: look for a loop of rounds
                    g=(s.q,sig(L,R)); v=cnt(L,R); h=seen.get(g)
                    if h is None: seen[g]=[v,None]
                    else:
                        d=[a-b for a,b in zip(v,h[0])]
                        if d==h[1] and any(x<0 for x in d):
                            k=min((a-MARGIN)//-x for a,x in zip(v,d) if x<0)
                            if k>0:
                                i=0
                                for S in(L,R):
                                    for e in S: e[1]+=k*d[i]; i+=1
                                seen.pop(g); continue
                        h[0]=v; h[1]=d
def words(R): return [(w[::-1],n) for w,n in reversed(R)]
def tp(d):
    p=d.split(); s=[('0',1),('10',int(p[0][1:]))]
    for b in p[1:-1]: m=re.match(r'(\d+)(?:a(\d+))?$',b); s+=[('0',1),('10',1),('110',int(m[1])),('10',int(m[2] or 0))]
    return s+[('0',1),('10',1),('110',int(p[-1][1:])),('1',1)]
def direct(s,ends):
    t=dict(enumerate(''.join(w*n for w,n in s))); p=0;q='B';lo=0
    n=0
    while ends:
        c=t.get(p,'0')
        if q=='B' and c=='0' and n:
            while lo<p and t.get(lo,'0')=='0': lo+=1
            if lo>=p: ends-=1; lo=p; 
            if not ends: break
        x=T[q+c]
        if x is None: return 'HALT'
        t[p],m,q=x; p+=m; lo=min(lo,p); n+=1
    return ''.join(t.get(i,'0') for i in range(p,max(t)+1)).rstrip('0')
def st(R):
    """the tape in words a, b, 0, 1 with counts; does not depend on how the blocks are cut"""
    out=[]; p=''
    def add(t,n=1):
        if out and out[-1][0]==t: out[-1][1]+=n
        elif n: out.append([t,n])
    def eat(p,w):
        t=[]; p+=w
        while 1:
            if p.startswith('110'): t.append('b'); p=p[3:]
            elif p.startswith('10'): t.append('a'); p=p[2:]
            elif p.startswith('0'): t.append('0'); p=p[1:]
            elif p.startswith('111'): t.append('1'); p=p[1:]
            else: return t,p
    for w,n in words(R):
        while n:
            t,q=eat(p,w); n-=1
            for x in t: add(x)
            if q==p and len(set(t))==1 and n: add(t[0],n*len(t)); n=0
            p=q
    return out+[p]
def cells(R): return ''.join(w*n for w,n in words(R)).rstrip('0')
def total(R): return sum(len(w)*n for w,n in R)
def short(R):
    """the tape in words after the first 0, every run cut to 30 copies"""
    *o,rest=st([[w,min(n,40)] for w,n in R]); return ''.join(x*min(n,30) for x,n in o)[1:]+rest
def nblocks(o):
    """segments 0 a b^y a^z between the head (a^x, 0 a^x or a 0 a^x) and the tail"""
    return o[re.match(r'^a?0a+(?=0)|^a*(?=0)|^',o).end():].count('0a')-1
def show(o): return re.sub(r'(.)\1*',lambda m:m[1]+(('^%d'%len(m[0]) if len(m[0])<28 else '^N') if len(m[0])>1 else '')+' ',o)
def skip(R,hist):
    """main loops: the same words after p passes, twice, with the same change of the counts"""
    v=[n for _,n in R]; hist.append((tuple(w for w,_ in R),v))
    for p in (5,6,7,8):
        if len(hist)>2*p and all(hist[-1-j][0]==hist[-1-j-p][0] for j in range(p)) and hist[-1][0]==hist[-1-2*p][0]:
            d=[a-b for a,b in zip(v,hist[-1-p][1])]
            if any(d) and d==[a-b for a,b in zip(hist[-1-p][1],hist[-1-2*p][1])]:
                if min(d)>=0: sys.exit('grows for ever: '+show(short(R)))
                k=min((a-60)//-x for a,x in zip(v,d) if x<0)
                if k>0:
                    for e,x in zip(R,d): e[1]+=k*x
                    hist.clear(); return True
    return False
def follow(m,secs,log=None):
    t0=time.time(); hist=collections.deque(maxlen=20); c=collections.Counter(); first={}; n=j=0
    while time.time()-t0<secs:
        try: m.one_pass()
        except Halt: print('HALTS in pass',n+1); break
        n+=1; o=short(m.R); k=nblocks(o); c[k]+=1; L=len(str(total(m.R)))-1
        if k>=0: first.setdefault(k,'pass %d, about 10^%d cells: %s'%(n,L,show(o)))
        if log: print(n,L,k,show(o),file=log)
        j+=skip(m.R,hist)
    print('%d passes and %d skipped loops, tape length about 10^%d; births %d, unsafe %d'%(n,j,len(str(total(m.R)))-1,m.birth,m.unsafe))
    for k in sorted(first): print('%d ordinary blocks: %d left-end tapes, first at'%(k,c[k]),first[k])
def test(N,seed):
    random.seed(seed); r=random.randrange; bad=0
    for _ in range(N):
        K=random.choice((5,12,40)); s=tp('x%d %s c%d'%(r(3*K),' '.join('%d%s'%(r(K),'a%d'%r(K) if r(2) else '') for _ in range(r(5))),r(K))); k=r(6)+1; m=M(s)
        try:
            for _ in range(k): m.one_pass()
            b=cells(m.R)
        except Halt: b='HALT'
        bad+=direct(s,k)!=b
    print(N,'tapes,',bad,'different')
def plain(steps):
    W={'a':'10','b':'110','0':'0','1':'1'}; o=subprocess.run(['./one_step',str(steps),'10000000','1'],input='A\n',capture_output=True,text=True).stdout.split(); pl={}
    for i,x in enumerate(x for x in o if x not in ('END','HALT')): pl.setdefault(''.join(W[c] for c in x),i)
    top=max(map(len,pl)); m=M(); hist=collections.deque(maxlen=20); n=hit=j=0; last=-1; order=True
    while 1:
        m.one_pass()
        if total(m.R)>top: break
        n+=1; t=cells(m.R)[1:]
        if t in pl: hit+=1; order&=pl[t]>last; last=pl[t]
        j+=skip(m.R,hist)
    print('%d left-end tapes in the plain run; %d after %d skipped loops here, %d of them in the plain run, in the same order: %s'%(len(pl),n,j,hit,order))
def rule(N):
    ok=0; seg=lambda y,z:[('0',1),('10',1),('110',y),('10',z)]
    for _ in range(N):
        D=random.choice((1,3,10,25)); r=lambda:random.randrange(1,10**D+9); j=2*r()+1; z=r()+3; rest=seg(r(),r())+seg(r(),0)+[('1',1)]
        m=M([('0',2),('10',1)]+seg(4*j+1,z)+rest)
        for _ in range(9): m.one_pass()
        ok+=st(m.R)==st(M([('0',2),('10',10)]+seg(1,(9*j+1)//2)+seg(j+1,z-4)+rest).R)
    print('0 a 0 a b^(4j+1) a^z REST  ->  0 a^10 0 a b a^((9j+1)/2) 0 a b^(j+1) a^(z-4) REST in 9 passes (j odd, z >= 4): %d of %d'%(ok,N))
if __name__=='__main__':
    a=sys.argv
    if a[1]=='run': follow(M(),float(a[2]),open(a[3],'w') if len(a)>3 else None)
    elif a[1]=='random':
        random.seed(int(a[3])); D=int(a[4]); r=lambda d:random.randrange(10**(d-1),10**d)
        follow(M([('0',1),('10',r(D)),('0',1),('10',1),('110',r(D-1)),('10',r(D)),('0',1),('10',1),('110',r(D-1)),('1',1)]),float(a[2]))
    elif a[1]=='test': test(int(a[2]),int(a[3]))
    elif a[1]=='plain': plain(int(float(a[2])) if len(a)>2 else 20000000000)
    elif a[1]=='rule': rule(int(a[2]))
