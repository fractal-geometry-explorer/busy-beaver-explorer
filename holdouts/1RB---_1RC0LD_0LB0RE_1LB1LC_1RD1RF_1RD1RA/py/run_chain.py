#!/usr/bin/env python3
"""Write the Lean chain from blank tape to the start of loop 4 (lean/Run00.lean ... and RunChain.lean).

The trace: every turn of the run that ends a leftward run of at least 6 cells, and every left-end event, with step
numbers and the tape in words (c/run_trace.cpp: g++ -O2 -o run_trace c/run_trace.cpp; ./run_trace 8437000000 6 > tr.txt).
Each pair of consecutive turns becomes one link: a run of eat or unwind rounds (eats_den, unwinds_den, unwsX1_den), a
stretch of the main loop (main_loops_den), or one sweep proved by bbtools.symtm on the concrete tape (counts as
numbers; a block of words 110 is offered in pairs when the sweep converts it).  Every link is glued to the next by
comparing cells (RunLib.den_congr, by decide +kernel).

usage: python3 py/run_chain.py tr.txt lean [LOOP (default 4)] [LIMIT] [PER_FILE]
The chain ends at the left-end event where loop LOOP starts; RunChain.lean imports its last file.
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../tools/py'))
import sys, re, json, collections
from bbtools.symtm import *
from bbtools.machine import Machine
M="1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA"
m=Machine.parse(M)
def toks(s):
    out=[]
    for t in s.split():
        if '^' in t: c,n=t.split('^'); out.append((c,int(n)))
        else: out.append((t,1))
    return out
W={'a':'10','b':'110','1':'1','0':'0'}
def tstr(ts):
    o=[]
    for c,n in ts:
        if n==1: o.append(' '.join(W[c]))
        else: o.append('(%s)^%d'%(W[c],n))
    return ' '.join(o)
def P(line):
    st,rest=line.split(' ',1)
    if rest.startswith('E|'): kind='E'; left=''; head='B0'; right=rest[5:]
    else: kind='T'; left,head,right=rest[2:].split('|')
    return dict(st=int(st),kind=kind,L=toks(left),h=head,R=toks(right.strip()))
def cstr(t): return ('0^inf '+tstr(t['L'])+' %s> %s '%(t['h'][0],t['h'][1])+tstr(t['R'])+' 0^inf').replace('  ',' ')
def cterm(t): return cfg_term(Config.parse(cstr(t)))
def Lterm(ts): return left_term(tokens('0^inf '+tstr(ts)))
def Rterm(ts): return right_term(tokens(tstr(ts)+' 0^inf'))
def splitL(t):
    L=t['L']
    if L and L[-1][0]=='1': return L[:-1],L[-1][1]
    return L,0
def splitR(t):
    # right after head cell: a^r 0 a b^Y REST
    R=t['R']; i=0; r=0
    if i<len(R) and R[i][0]=='a': r=R[i][1]; i+=1
    if i+1<len(R) and R[i]==('0',1) and R[i+1][0]=='a':
        an=R[i+1][1]
        if an>1: rest=[('a',an-1)]+R[i+2:]; return r,0,rest   # 0 a a^(an-1): Y=0, REST starts with a's
        j=i+2; Y=0
        if j<len(R) and R[j][0]=='b': Y=R[j][1]; j+=1
        return r,Y,R[j:]
    return None
def eatf(t):
    if t['kind']!='T' and t['kind']!='E': return None
    if t['h']!='B0': return None
    s=splitR(t)
    if s is None: return None
    L,k=splitL(t); return (tuple(L),k,s[0],s[1],tuple(s[2]))
def unwf(t):
    if t['kind']!='T' or t['h']!='C1': return None
    s=splitR(t)
    if s is None: return None
    L,k=splitL(t); return (tuple(L),k,s[0],s[1],tuple(s[2]))

def mlf(t):
    if t['kind']!='E': return None
    R=t['R']
    if len(R)<7: return None
    (c0,n0),(c1,x),(c2,n2),(c3,n3),(c4,y),(c5,z),(c6,n6)=R[:7]
    if not (c0=='0' and n0==1 and c1=='a' and c2=='0' and n2==1 and c3=='a' and n3==1 and c4=='b' and c5=='a' and c6=='0' and n6==1): return None
    if len(R)<8 or R[7][0]!='a': return None
    if x<10 or (x-10)%6 or y!=(x-10)//6+1: return None
    an=R[7][1]; rest=([('a',an-1)] if an>1 else [])+R[8:]
    return ((x-10)//6, z, tuple(rest))

def build(turns):
    N=len(turns); E=[i for i,t in enumerate(turns) if t['kind']=='E']
    epos={i:k for k,i in enumerate(E)}
    items=[]; i=0
    while i<N-1:
        t=turns[i]
        # main loop
        if i in epos:
            k=epos[i]; mm=0; a=mlf(t)
            while a and k+6*(mm+1)<len(E):
                b=mlf(turns[E[k+6*(mm+1)]])
                if b and b[0]==a[0]+mm+1 and b[1]==a[1]-2*(mm+1) and b[2]==a[2]: mm+=1
                else: break
            if mm>0:
                j=E[k+6*mm]; items.append(('ml',i,j,(a[0],a[1]-2*mm,mm,a[2]))); i=j; continue
        # eat chain
        a=eatf(t); j=i
        while a and j+1<N:
            b=eatf(turns[j+1]); A=eatf(turns[j])
            if b and A[2]>=3 and b==(A[0],A[1]+1,A[2]-2,A[3]+1,A[4]): j+=1
            else: break
        if j>i:
            L,k,r,Y,R=a; n=j-i; items.append(('eats',i,j,(L,R,n,k,r-2*n-1,Y))); i=j; continue
        a=unwf(t); j=i
        while a and j+1<N:
            b=unwf(turns[j+1]); A=unwf(turns[j])
            if b and A[1]>=3 and b==(A[0],A[1]-3,A[2],A[3]+1,A[4]) and A[2]!=2 and A[2]!=0: j+=1
            else: break
        if j>i:
            L,k,X,Y,R=a; n=j-i; items.append(('unw' if X>=3 else 'unw1',i,j,(L,R,n,k-3*n,X,Y))); i=j; continue
        items.append(('one',i,i+1,None)); i+=1
    return items


def tstr2(ts,mode):
    o=[]
    for c,n in ts:
        if c=='b' and n>=4 and mode:
            q,r=divmod(n,2)
            s='(110110)^%d'%q
            o.append(('1 1 0 '+s if mode==1 else s+' 1 1 0') if r else s)
        elif n==1: o.append(' '.join(W[c]))
        else: o.append('(%s)^%d'%(W[c],n))
    return ' '.join(o)
def cstr2(t,mode): return ('0^inf '+tstr2(t['L'],mode)+' %s> %s '%(t['h'][0],t['h'][1])+tstr2(t['R'],mode)+' 0^inf').replace('  ',' ')
import time, os
TRACE=sys.argv[1]; OUT=sys.argv[2]; LOOP=int(sys.argv[3]) if len(sys.argv)>3 else 4; LIMIT=int(sys.argv[4]) if len(sys.argv)>4 else 10**9; PER=int(sys.argv[5]) if len(sys.argv)>5 else 100
lines=[l for l in open(TRACE) if not l.startswith('HALT')]
turns=[P(l) for l in lines]
items=build(turns)
mls=[x for x in items if x[0]=='ml']
stop=mls[LOOP-1][1]
items=[x for x in items if x[2]<=stop][:LIMIT]
Bs={0:'false',1:'true'}
def runs_right(tks):
    out=[]
    for t in tks:
        if isinstance(t,Blank): break
        if isinstance(t,int): out.append(((t,),1))
        elif isinstance(t,Rep):
            assert t.n.is_const() if hasattr(t.n,'is_const') else True
            n=t.n.k
            if n: out.append((t.word,n))
        else: raise Exception('ctx')
    return out
def runs_left(tks):
    out=[]
    for t in reversed(tks):
        if isinstance(t,Blank): break
        if isinstance(t,int): out.append(((t,),1))
        elif isinstance(t,Rep):
            n=t.n.k
            if n: out.append((tuple(reversed(t.word)),n))
        else: raise Exception('ctx')
    return out
def dl(rs): return '['+', '.join('([%s], %d)'%(', '.join(Bs[b] for b in w),n) for w,n in rs)+']'
def cfgden(c):
    return '⟨den %s, den %s, .%s⟩'%(dl(runs_left(c.left)),dl(runs_right(c.right)),STATES[c.state])
def cden_parts(t):
    c=Config.parse(cstr(t)); return dl(runs_left(c.left)),dl(runs_right(c.right)),STATES[c.state]
def Lden(ts): return dl(runs_left(tokens('0^inf '+tstr(ts))))
def Rden(ts): return dl(runs_right(tokens(tstr(ts)+' 0^inf')))
def restate(txt, start, fin):
    L=txt.split('\n')
    assert L[1].startswith('    steps (')
    n=L[1][len('    steps ('):].split(')',1)[0]
    L[1]='    steps (%s) %s = some %s := by'%(n,cfgden(start),cfgden(fin))
    return '\n'.join(L)
def oneproof(i,name):
    best=None
    for mode in (0,1,2):
        a=cstr(turns[i]) if mode==0 else cstr2(turns[i],mode)
        try:
            st=Config.parse(a)
            txt,f=prove(m,name,st,Config.parse(cstr(turns[i+1])),max_seg=400)
        except Exception as e:
            continue
        txt=restate(txt,st,f)
        if best is None or len(txt)<len(best): best=txt
        if len(best)<20000: break
    if best is None: raise Exception('no proof for %d'%i)
    return best
DC=' (den_congr (by decide +kernel))'*4
GE='glueE (c₁ := S%dl) (c₂ := S%dr) (d₁ := S%dl) (d₂ := S%dr) (%s)'+DC
GL='glue (c₁ := S%sl) (c₂ := S%sr) (d₁ := S%sl) (d₂ := S%sr) G%s (den_congr (by decide +kernel)) (den_congr (by decide +kernel)) (den_congr (by decide +kernel)) (den_congr (by decide +kernel))'
HDR='''import PREV

/-! Links of the run from blank tape to the start of loop 3, written by `py/run_chain.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace H68492.Run

open TM H68492

'''
files=[]; cur=[]; prev_mod='RunLib'; nfile=0
def flush():
    global cur, prev_mod, nfile
    if not cur: return
    name='Run%02d'%nfile
    body=HDR.replace('PREV',prev_mod)+'\n'.join(cur)+'\nend H68492.Run\n'
    open(os.path.join(OUT,name+'.lean'),'w').write(body)
    files.append(name); prev_mod=name; nfile+=1; cur=[]
defd=set()
def D(i):
    if i in defd: return ''
    defd.add(i); a,b,q=cden_parts(turns[i])
    return 'def S%dl : List (List Bool × Nat) := %s\ndef S%dr : List (List Bool × Nat) := %s\ndef S%d : Config := ⟨den S%dl, den S%dr, .%s⟩\n'%(i,a,i,b,i,i,i,q)
s0=Config.parse("0^inf A> 0^inf")
gi,f0=prove(m,'G_init',s0,Config.parse(cstr(turns[0])))
gi=restate(gi,s0,f0)
cur.append(D(0)+gi+'\n\ndef S_initl : List (List Bool × Nat) := []\ndef S_initr : List (List Bool × Nat) := []\ntheorem R0 : ∃ t, steps t init = some S0 := '+GL%('_init','_init','0','0','_init')+'\n')
cnt=0; t0=time.time()
for it in items:
    kind,i,j,d=it
    s=D(i)+D(j)
    if kind=='one':
        s+=oneproof(i,'G%d'%i)+'\n\n'
        s+='theorem X%d : ∃ t, steps t S%d = some S%d := %s\n'%(i,i,j,GL%(i,i,j,j,i))
    elif kind=='eats':
        L,R,n,k,r,Y=d
        s+='theorem X%d : ∃ t, steps t S%d = some S%d := '%(i,i,j)+GE%(i,i,j,j,'eats_den %s %s %d %d %d %d'%(Lden(L),Rden(R),n,k,r,Y))+'\n'
    elif kind=='unw':
        L,R,n,k,X,Y=d
        s+='theorem X%d : ∃ t, steps t S%d = some S%d := '%(i,i,j)+GE%(i,i,j,j,'unwinds_den %s %s %d %d %d %d'%(Lden(L),Rden(R),X-3,n,k,Y))+'\n'
    elif kind=='unw1':
        L,R,n,k,X,Y=d
        s+='theorem X%d : ∃ t, steps t S%d = some S%d := '%(i,i,j)+GE%(i,i,j,j,'unwsX1_den %s %s %d %d %d'%(Lden(L),Rden(R),n,k,Y))+'\n'
    elif kind=='ml':
        a,z,mm,rest=d
        s+='theorem X%d : ∃ t, steps t S%d = some S%d := '%(i,i,j)+GE%(i,i,j,j,'main_loops_den %s %d %d %d'%(Rden(rest),mm,a,z))+'\n'
    s+='theorem R%d : ∃ t, steps t init = some S%d := chain R%d X%d\n'%(j,j,i,i)
    cur.append(s); cnt+=1
    if cnt%PER==0: flush()
flush()
print(files,'items',len(items),'last',items[-1][2],turns[items[-1][2]]['st'],'time',round(time.time()-t0,1))
open(os.path.join(OUT,'files.txt'),'w').write(' '.join(f+'.lean' for f in files)+' RunChain.lean')
open(os.path.join(OUT,'RunChain.lean'),'w').write('import %s\n\n/-! The last file of the chain, written by `py/run_chain.py`. -/\n'%files[-1])
