import sys,os
from collections import defaultdict
sys.setrecursionlimit(100000)
TOKS=['0110','0010','1100','0000']
JMAX=int(os.environ.get('JMAX','7')); KMAX=int(os.environ.get('KMAX','3')); MAXN=int(os.environ.get('MAXN','10000000')); LKEEP=int(os.environ.get('LKEEP','8'))
RULES=[('01','00',0),('000','011',0),('0010','0110',1),('00110','01100',1),('0011100','0110110',1),('1100','1100',2),('1101100','1100',7)]
F0="0011100"+"1100"*8+"0110"+"01"+"0110"*11+"0"
UP=F0.replace('0','O').replace('1','I')
def plain(s): return s.replace('O','0').replace('I','1')
over=set()
# state: (c, regs) regs=(f1,j1,f2,j2,...,fk,jk,flast); f in E,P,A ; final region: tokens then 0^inf; E final = all zero
RC=int(os.environ.get('RC','3'))
import itertools
CONC=[''.join(p) for p in itertools.product(TOKS,repeat=RC)]
def cat(a,b):
    if a is None or b is None: return None
    r=a+b
    return r if len(r)<=4*RC else None
def strip0(r):
    if r is None: return r
    while r.endswith('0000'): r=r[:-4]
    return r
def merge_end(regs):
    regs=regs[:-1]+(strip0(regs[-1]),)
    while len(regs)>=3 and regs[-1] is not None:
        j=regs[-2]; f=regs[-3]
        s=j+regs[-1]
        pad=s+'0'*((-len(s))%4)
        if all(pad[i:i+4] in TOKS for i in range(0,len(pad),4)):
            regs=regs[:-3]+(strip0(cat(f,pad)) if f is not None else None,)
        else: break
    return regs
def norm(s,regs):
    k=max((i for i,ch in enumerate(s) if ch in 'OI'),default=-1)
    U,L=s[:k+1],s[k+1:]
    nf=''
    while len(L)>=4 and L[-4:] in TOKS:
        nf=L[-4:]+nf; L=L[:-4]
    if nf: regs=merge_end((cat(nf,regs[0]),)+regs[1:])
    if not L: return (U,regs)
    if U and len(L)<=LKEEP: return (U+L,regs)
    i=0
    while i+4<=len(L) and L[i:i+4] in TOKS: i+=4
    tail=L[i:]
    if len(tail)<=JMAX:
        if (len(regs)-1)//2>=KMAX: over.add((s,regs)); return None
        return (U,merge_end((L[:i] if i<=4*RC else None,tail)+regs))
    return (U+L,regs)
def pops(st):
    c,regs=st
    if c: return [(c[0],(c[1:],regs))]
    f=regs[0]; res=[]
    if f is None:
        for t in TOKS:
            for g in [None]+CONC: res.append((t[0],(t[1:],(g,)+regs[1:])))
        return res
    if f: return [(f[0],(f[1:4],(f[4:],)+regs[1:]))]
    if len(regs)==1: return [('0',('000',('',)))]
    j=regs[1]; return [(j[0],(j[1:],regs[2:]))]
PRE=set(r[0][:i] for r in RULES for i in range(len(r[0])))
def expand(st,pref=''):
    p=plain(pref)
    for r in RULES:
        if r[0]==p: yield r,st,pref; return
    if p not in PRE: yield None,pref,None; return
    for ch,rest in pops(st): yield from expand(rest,pref+ch)
def case(rep,win): return ''.join((r.replace('0','O').replace('1','I') if w in 'OI' else r) for r,w in zip(rep,win))
def push(st,w):
    if st is None: return None
    return norm(w+st[0],st[1])
Sum=defaultdict(set); Reach=set(); work=[]; inwork=set(); callers=defaultdict(set); bad={}; PROV={}; CUR=[None]
def call(q,cl):
    callers[q].add(cl)
    if q not in PROV: PROV[q]=(cl,CUR[0])
    if q not in Reach: Reach.add(q); work.append(q); inwork.add(q)
    return Sum[q]
def chain(q):
    k=0
    while q in PROV and k<8:
        cl,info=PROV[q]; print('   ',q[0][-60:],q[1],'<- rule',info,flush=True)
        if not isinstance(cl,tuple) or (cl and cl[0]=='TOP'): break
        q=cl; k+=1
def rule(q):
    out=set()
    for r,p,win in expand(q):
        CUR[0]=(r[0] if r else None,win)
        if r is None:
            if q not in bad:
                bad[q]=p; print('BADNOW',q,p,flush=True); chain(q)
            continue
        pre,rep,kind=r
        rp=case(rep,win)
        if kind==0: out.add(push(p,rp)); continue
        for pp in list(call(p,q)):
            if kind==1: out.add(push(pp,rp))
            elif kind==2:
                for p3 in list(call(pp,q)): out.add(push(p3,rp))
            else:
                a=push(pp,case('110',win[4:7]))
                if a is None: continue
                for p3 in list(call(a,q)): out.add(push(p3,case('1100',win[:4])))
    out.discard(None)
    return out

import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/py')
from vx import *
def settle():
    while work:
        q=work.pop(); inwork.discard(q); o=rule(q)
        if not o<=Sum[q]:
            Sum[q]|=o
            for cl in callers[q]:
                if cl!='X' and cl not in inwork: work.append(cl); inwork.add(cl)
def F(S):
    for q in S: call(q,'X')
    settle()
    out=set()
    for q in S: out|=Sum[q]
    return frozenset(out)
def Fpow(S,N):
    seen={}; seq=[]
    S=frozenset(S); k=0
    while k<N:
        if S in seen:
            st=seen[S]; per=k-st
            rem=(N-k)%per
            return seq[st+rem]
        seen[S]=k; seq.append(S); S=F(S); k+=1
    return S
def tailset(S):
    out=set(); badfirst=False
    for q in S:
        for ch,rest in pops(q):
            if ch=='0': out.add(norm(rest[0],rest[1]))
            else: badfirst=True
    return frozenset(out),badfirst
F0="0011100"+"1100"*8+"0110"+"01"+"0110"*11+"0"
x=VX(M1); x.start()
E0=int(os.environ.get('E0','7'))
while x.round_no<4*E0: x.round()
w=x.word()
while w.startswith('00110'): w=w[5:]
X=w[len(F0):]
T=frozenset([norm(X,('',))])
print('start',T,flush=True)
allT=set(); ep=0
frontier=[T]
seenT=set()
while frontier:
    T=frontier.pop()
    if T in seenT: continue
    seenT.add(T)
    A=Fpow(T,2047)
    B,bf=tailset(A)
    if bf: print('FIRST BIT 1 possible', flush=True)
    C=Fpow(B,253954)
    ep+=1
    print('epoch',ep,'|T|',len(T),'|C|',len(C),'reach',len(Reach),'bad',len(bad),'Tsets',len(seenT),flush=True)
    # merge: union over all to keep it finite
    U=frozenset(set(C)|allT)
    if not set(C)<=allT:
        allT|=set(C); frontier.append(frozenset(allT))
print('DONE reach',len(Reach),'bad',len(bad),'allT',len(allT))
for q in list(allT)[:30]: print(' T',q)
