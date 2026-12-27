"""Is a finite set of local pieces of the block list closed under the sweeps?  (A trial; no setting closed.)

Values below C are exact, larger ones are kept mod M; a piece is G+1 tokens, a done block's `. 0 ! 1 .` counted as one
token.  The set starts from the list after WARMUP sweeps and grows until it is closed, meets a window whose sweep may
halt (HALT), meets one it cannot follow (NOT COVERED), or the time is up.  Windows without a rule in py/mac14.py are run
on the machine itself.  Only if it closed would the last part matter: it walks the real list and checks that every piece
is in the set.

usage: python3 py/list_closure.py C M G SECONDS [WARMUP [- TEST_SWEEPS]]
"""
import os,sys,time
from collections import defaultdict,deque
C,MO,G,SEC=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
D=('.',0,'!',1,'.'); END='$'
NT=12+G  # tokens looked at from the window on
class Unknown(Exception): pass
class Need(Exception): pass
# values: int < C exact; ('b',r) any v>=C, v%MO==r
def norm(v): return v if v<C else ('b',v%MO)
def add(v,k):
    if type(v) is int: return [norm(v+k)]
    if k>=0: return [('b',(v[1]+k)%MO)]
    out=[('b',(v[1]+k)%MO)]
    for u in range(C+k,C):
        if (u-k)%MO==v[1]: out.append(u)
    return out
def plus(v,w,k):
    if type(v) is int and type(w) is int: return norm(v+w+k)
    r=lambda z:z if type(z) is int else z[1]
    return ('b',(r(v)+r(w)+k)%MO)
isv=lambda t: type(t) is int or type(t) is tuple
def ge(v,k): return type(v) is tuple or v>=k
def rule(T,own):
    """T: tokens from the window on, ending in $ if the list ends. yields (rule name, new tokens)"""
    x=T[0]
    fin=T.index(END) if END in T else None
    n=fin if fin is not None else 10**9
    def g(t):
        if t<n:
            if t>=len(T): raise Need()
            return T[t]
        return '.' if t%2 else 0
    def rep(k,new):
        if n<=k: return tuple(new)+(END,)
        return tuple(new)+T[k:]
    if n==9 and T[1:6]==D and T[6:9]==(1,'!',0):
        return [('append',rep(9,(x,)+D+(2,)+D+(1,'!',0)))]
    def ones(l,name): return [(name,r) for r in l]
    if not own and tuple(g(t) for t in range(1,8))==('.',0,'!',0,'!',1,'.'):
        z=g(8); return [('fold',rep(9,(plus(x,z,3),)))]
    if not own and g(1)=='!' and g(2)==0 and g(3)=='.' and 4<n-1:
        return [('fold2',rep(5,(plus(x,g(4),1),)))]
    s,y,nn=g(1),g(2),g(3)
    if ge(y,2):
        return [('pair',rep(3,(plus(x,0,4),'!' if s=='.' else '.',y2))) for y2 in add(y,-1)]
    x4=plus(x,0,4)
    if y==1:
        if s=='!': return [('p1!',rep(3,(x4,'.',0)))]
        if nn=='.': return [('p1..',rep(5,(plus(x,g(4),5),)))]
        return [('p1.!',rep(3,(x4,'!',0)))]
    g4=g(4)
    if s=='.' and nn=='.' :
        if g4==0 and g(5)=='.' and g(6)==0 and g(7)=='!' and g(8)==1 and g(9)=='.' and 10<n:
            return [('restart2',rep(10,(x,)+D+(2,'!',1,'.')))]
        return [('next',rep(5,(x,)+D+(1,'!',g4)))]
    if s=='!' and nn=='!':
        if g(5)=='.': return [('merge!',rep(6,(plus(x,g4,4),'.')) if n>5 else (plus(x,g4,4),END))]
        if 5<n-1: return [('merge!!',rep(6,(plus(x,g4,4),'!')))]
    if s=='.' and nn=='!':
        if ge(g4,2): return [('mid.!',rep(5,(x,)+D+(3,'.',v))) for v in add(g4,-2)]
        if g4==0 and 4>=n-1: return [('end.!',rep(5,(x4,'!',0)))]
        if g4==0 and g(5)=='.' and ge(g(6),1): return [('mid0.',rep(7,(x4,'!',g(6))))]
        if g4==0 and g(5)=='!' and ge(g(6),2): return [('mid0!',rep(7,(plus(x,0,6),'.',v))) for v in add(g(6),-2)]
    if s=='!' and nn=='.' and 2>=n-1: return [('end!',rep(3,(plus(x,0,1),)+D+(1,'!',0)))]
    raise Unknown()
def trim(T):
    if T[-1]==END:
        while len(T)>=4 and T[-2]==0 and T[-3]=='.': T=T[:-3]+(END,)
    return T
def split(T):
    """move finished blocks off the front: returns (moved tokens, rest)"""
    i=0
    while True:
        if T[i+1:i+6]==D:
            rest=T[i+6:]
            if len(rest)<4 and END not in rest: raise Need()
            if rest==(1,'!',0,END) or rest==(END,): return T[:i],T[i:]
            i+=6; continue
        if len(T)-i<6 and END not in T: raise Need()
        return T[:i],T[i:]
def sub(T,own):
    a,b=split(T)
    return [(r,a+c) for r,c in rule(b,own)]
from functools import lru_cache
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from tmsweep import T as TM
from mac14 import canon
class Halt(Exception): pass
def bits(L): return ''.join('10'*t if type(t) is int else ('0' if t=='.' else '1') for t in L)
FB={}
def real(T,own):
    if (T,own) not in FB: FB[T,own]=real_(T,own)
    r=FB[T,own]
    if type(r) is str: raise (Halt if r=='halt' else Need if r=='need' else Unknown)()
    return r
def real_(T,own):
    '''one sweep of the machine itself on the window'''
    con=[]
    for t in T:
        if t==END: break
        con.append(t if type(t) is not tuple else C+4*MO+(t[1]-C)%MO)
    fin=END in T
    pre=[] if own else [20]+list(D)+[5]+list(D)
    s='1'+bits(pre+con); off=60; tape=[0]*off+[int(c) for c in s]; p=off; lo=off; q='A'; n=0; top=p
    while True:
        if p>=len(tape):
            if fin: tape.append(0)
            else: return 'need'
        if n and p==lo and q=='A' and tape[p]==1: break
        t=TM[q,tape[p]]
        if t is None: return 'halt'
        tape[p]=t[0];p+=t[1];q=t[2];lo=min(lo,p);top=max(top,p);n+=1
        if n>200000: return 'long'
    out=canon(''.join(map(str,tape[p+1:])))
    if not own:
        if out[0]!=18 or tuple(out[1:6])!=D or out[6]!=5 or tuple(out[7:12])!=D: return 'odd'
        out=out[12:]
    else: out[0]+=2
    # the part never read must come back token by token
    if not fin:
        used=len(s)-(len(tape)-1-top)  # cells of s that were read
        # number of tokens of T entirely unread
        k=0; tot=0
        while k<len(con) and tot+len(bits(con[len(con)-1-k:len(con)-k]))<=len(tape)-1-top: tot+=len(bits(con[len(con)-1-k:len(con)-k])); k+=1
        if k<1 or out[-k:]!=con[-k:]: return 'need'
        res=[norm(x) if type(x) is int else x for x in out[:-k]]+list(T[-k:])
    else: res=[norm(x) if type(x) is int else x for x in out]+[END]
    return [('real',trim(tuple(res)))]
ext=defaultdict(set); wait=defaultdict(list); grams=set(); seen={}; todo=deque(); rules=defaultdict(int); REAL={}
B='|'
def ex(T):
    out=[]
    for t in T:
        if t==B: out+=D
        else: out.append(t)
    return tuple(out)
def co(T):
    """read blocks from the left: value, then `. 0 ! 1 .` as one bar"""
    out=[]; i=0; n=len(T)
    while i<n:
        out.append(T[i]); i+=1
        if T[i:i+5]==D: out.append(B); i+=5
        elif i<n: out.append(T[i]); i+=1
    return tuple(out)
def push(st,why):
    if st not in seen: seen[st]=why; todo.append(st)
def addgrams(T):
    if T[-1]==END:
        for i in range(max(0,len(T)-G),len(T)-1):
            if T[i]==B: push(('f',(),T[i:],False),'refill')
    for i in range(len(T)-G):
        w=T[i:i+G+1]
        if w in grams: continue
        grams.add(w)
        for h in range(G):
            k=w[h:G]
            if w[G] not in ext[k]:
                ext[k].add(w[G])
                for f,why in list(wait[k]): f(w[G])
        if w[0]==B: push(('f',(),w,False),'refill')
def grow(kind,L,T,own,st):
    k=(L+T)[-G:]
    def f(t): push((kind,L,T+(t,),own),st)
    wait[k].append((f,st))
    for t in list(ext[k]): f(t)
RAW=11
def process(st):
    kind,L,T,own=st
    if kind=='f':
        if T[-1]==END or len(T)>=2+G: push(('a',('^',),co(trim((2,'.')+ex(T[1:]))),True),st)
        else: grow('f',L,T,own,st)
        return
    if kind=='a':
        if len(T)<4 and END not in T: return grow('a',L,T,own,st)
        if T[1]==B and T[2:] not in((1,'!',0,END),(END,)):
            if END in T or len(T)>=6: return push(('a',(L+T[:2])[-G:],T[2:],False),st)
            return grow('a',L,T,own,st)
        # the changed cells plus G tokens beyond must be known
        if END not in T:
            r=0;c=0
            while c<len(T) and r<RAW: r+=5 if T[c]==B else 1; c+=1
            if r<RAW or len(T)<c+G: return grow('a',L,T,own,st)
            T=T[:c+G]
        return push(('w',L,T,own),st)
    addgrams(L+T); E=ex(T)
    try: RR=rule(E,own)
    except (Unknown,Need):
        try: RR=real(E,own)
        except Need:
            if len(T)<40 and END not in T: return grow('w',L,T,own,st)
            raise Unknown()
        REAL[E,own]=RR[0][1]
    for r,N in RR:
        rules[r]+=1; N=co(trim(N)); addgrams(L+N); push(('a',L,N,own),(st,r))
def main():
    t0=time.time()
    from mac14 import step,find_active
    L=[0,'.',0,'!',1,'.',1,'!',0]
    for _ in range(int(sys.argv[5]) if len(sys.argv)>5 else 400): L,_r=step(L)
    while find_active(L)[0]==0: L,_r=step(L)
    ab=tuple(norm(x) if type(x) is int else x for x in L)+(END,)
    ab=co(ab); addgrams(ab[1:]); push(('a',ab[1:2],ab[2:],False),None)
    n=0; res='*** CLOSED ***'
    while todo:
        n+=1
        if n%1000==0 and time.time()-t0>SEC: res='time'; break
        st=todo.popleft()
        try: process(st)
        except Halt: res='HALT NOT COVERED '+' '.join(map(str,st[2]))+(' own' if st[3] else ''); break
        except Unknown:
            res='NOT COVERED '+' '.join(map(str,st[2]))+(' own' if st[3] else ''); break
    print(sys.argv[1:5],res,'| states',len(seen),'windows',sum(1 for x in seen if x[0]=='w'),'grams',len(grams),'%.0fs'%(time.time()-t0))
    print('  ',dict(rules))
    print('   by the machine itself:',len(REAL)); 
    for k,v in list(REAL.items())[:12]: print('      ',' '.join(map(str,k[0])),'own' if k[1] else '','->',' '.join(map(str,v)))
    if res[0] in 'NH':
        c=0; k=st
        while k and k!='refill' and c<16:
            w=seen[k]
            if type(w) is tuple and len(w)==2: print('   <-',w[1],'|',' '.join(map(str,w[0][1][-7:])),'#',' '.join(map(str,w[0][2]))); k=w[0]; c+=1
            else: k=w
        print('   start of this chain:',k)

if __name__=='__main__':
    main()
    if len(sys.argv)>7:   # soundness test: every factor and window of the real list run must be in the set
        from mac14 import step,find_active
        L=[0,'.',0,'!',1,'.',1,'!',0]
        for _ in range(int(sys.argv[5])): L,_r=step(L)
        while find_active(L)[0]==0: L,_r=step(L)
        miss=0
        for k in range(int(sys.argv[7])):
            ab=tuple(norm(x) if type(x) is int else x for x in L)+(END,); ab=co(ab)
            m=sum(1 for i in range(1,len(ab)-G) if ab[i:i+G+1] not in grams)
            if m: miss+=1; print('missing at sweep',k,L[:1],find_active(L)[0],[' '.join(map(str,ab[i:i+G+1])) for i in range(1,len(ab)-G) if ab[i:i+G+1] not in grams][:4],' '.join(map(str,L[find_active(L)[0]:][:14])),'|',' '.join(map(str,Lp[find_active(Lp)[0]:][:14])),_r) if miss<2 else 0
            Lp=L; L,_r=step(L)
        print('sweeps tested',int(sys.argv[7]),'with a missing piece',miss)
