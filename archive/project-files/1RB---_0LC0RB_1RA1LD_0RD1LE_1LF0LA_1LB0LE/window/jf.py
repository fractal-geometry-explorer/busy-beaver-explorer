#!/usr/bin/env python3
"""Junction calculus for the visit function V of the recursive program (6 December 2026).

Abstract tapes are a concrete prefix followed by regions N1 j1 N2 j2 ..., where each N is an arbitrary word of the
tokens 0110, 0010, 1100, 0000 and each j is a short junction word. The script computes, as a least fixed point, the
abstract results of a visit at every reachable abstract tape (calls are summarised, so R4 and R7 nest) and reports any
abstract tape on which no rule applies (a halt window).

One-junction lemma: MODE=J KMAX=2 for J in 000, 001, 011, 110 starts from the tape N.J.Y; each run closes with
8 abstract states, "bad 0" and "over 0", so tapes with one junction of these kinds are closed under V and never halt.
MODE=front (default) starts from the frozen front and over-approximates the counter; it finds spurious windows.

usage: MODE=110 KMAX=2 python3 py/junctions.py      (env: JMAX, KMAX, MAXN, SHOW)
"""
import sys,os
from collections import defaultdict
sys.setrecursionlimit(100000)
TOKS=['0110','0010','1100','0000']
JMAX=int(os.environ.get('JMAX','7')); KMAX=int(os.environ.get('KMAX','3')); MAXN=int(os.environ.get('MAXN','10000000'))
RULES=[('01','00',0),('000','011',0),('0010','0110',1),('00110','01100',1),('0011100','0110110',1),('1100','1100',2),('1101100','1100',7)]
F0="0011100"+"1100"*8+"0110"+"01"+"0110"*11+"0"
over=set()
def norm(s,js):
    # s concrete then N1 j1 N2 j2 ... (N regions arbitrary aligned token words)
    while len(s)>=4 and s[-4:] in TOKS: s=s[:-4]
    if not s: return ('',js)
    # parse s from head into tokens
    i=0
    while i+4<=len(s) and s[i:i+4] in TOKS: i+=4
    tail=s[i:]
    if len(tail)<=JMAX:
        if len(js)>=KMAX: over.add((s,js)); return None
        return ('',(tail,)+js)
    return (s,js)
def pops(st):
    c,js=st
    if c: return [(c[0],(c[1:],js))]
    res=[(t[0],(t[1:],js)) for t in TOKS]   # N1 nonempty
    if js: j=js[0]; res.append((j[0],(j[1:],js[1:])))   # N1 empty
    return res
PRE=set(r[0][:i] for r in RULES for i in range(len(r[0])))
def expand(st,pref=''):
    for r in RULES:
        if r[0]==pref: yield r,st; return
    if pref not in PRE: yield None,pref; return
    for ch,rest in pops(st): yield from expand(rest,pref+ch)
def push(st,w):
    return norm(w+st[0],st[1])
Sum=defaultdict(set); Reach=set(); work=[]; callers=defaultdict(set); bad={}
def call(q,cl):
    callers[q].add(cl)
    if q not in Reach: Reach.add(q); work.append(q)
    return Sum[q]
def rule(q):
    out=set()
    for r,p in expand(q):
        if r is None: bad[q]=p; continue
        pre,rep,kind=r
        if kind==0: out.add(push(p,rep)); continue
        for pp in list(call(p,q)):
            if kind==1: out.add(push(pp,rep))
            elif kind==2:
                for p3 in list(call(pp,q)): out.add(push(p3,rep))
            else:
                a=push(pp,'110')
                if a is None: continue
                for p3 in list(call(a,q)): out.add(push(p3,'1100'))
    out.discard(None)
    return out
top=set(); topwork=[]
def addtop(j,s):
    if s is None: return
    if (j,s) not in top: top.add((j,s)); topwork.append((j,s)); call(s,('TOP',j))
mode=os.environ.get('MODE','front')
if mode=='front': addtop(0,(F0,()))
else:
    if mode.startswith("c:"): call((mode[2:],()),"X")
    else: st=tuple(x for x in mode.split(",")) ; call(("",tuple(st)),"X")
n=0; epochs=set()
while (work or topwork) and n<MAXN:
    while work and n<MAXN:
        q=work.pop(); o=rule(q); n+=1
        if n%2000==0: print('..',n,len(Reach),len(bad),len(over),flush=True)
        if not o<=Sum[q]:
            Sum[q]|=o
            for cl in callers[q]:
                if isinstance(cl,tuple) and cl[0]=='TOP': topwork.append((cl[1],q))
                elif cl!='X' and cl not in work: work.append(cl)
    while topwork:
        j,q=topwork.pop()
        for s in list(Sum[q]):
            s2=push(s,'0')
            if s2 is None: continue
            if j<3: addtop(j+1,s2)
            else:
                c,js=s2; pre='00110'+F0
                if not c.startswith(pre): print('FRONT MISMATCH',c[:130],js); continue
                r=norm(c[len(pre):],js)
                epochs.add(r)
                if r is not None and r[0]=='' : addtop(0,(F0,r[1]))
                else: print('EPOCH ODD',r)
print('done',n,'reach',len(Reach),'bad',len(bad),'over',len(over),'epoch outs',epochs)
for q,p in list(bad.items())[:12]: print('BAD',q,p)
for o in list(over)[:5]: print('OVER',o)
if os.environ.get('SHOW'):
    for q in sorted(Reach,key=str): print(q, sorted(Sum[q],key=str))
q0=(mode[2:],()) if mode.startswith('c:') else None
if q0: print('SUM', sorted(Sum[q0],key=str))
