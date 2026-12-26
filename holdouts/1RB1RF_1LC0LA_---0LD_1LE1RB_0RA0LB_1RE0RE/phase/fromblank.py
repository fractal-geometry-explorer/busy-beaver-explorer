"""From blank tape to phase 300, the state the engine starts from: python3 fromblank.py (1 s).
Each phase by the proved rule (proved.py) where its conditions hold; by single token rules, without jumps, where they do not;
by both while the numbers are below 400. Then the state is compared with start300.txt."""
import os,sys
sys.dont_write_bytecode=True
from macro import M
from check_end import load
import proved
m=M(L=[0],R=[],acc=False);i=0
def lm():
    """the words after 0 B3 x, if the left side has that form"""
    t=m.L[::-1]
    if t[:8]!=[0,1,0,1,0,1,0,1] or t[8:9]==[0]: return
    t=t[8:];w=[];q=0
    while q<len(t):
        if t[q:q+3]==[1,0,2]: c='A';q+=3
        elif t[q:q+2]==[1,0]: c='B';q+=2
        else: c={1:'x',0:'z',2:'t'}[t[q]];q+=1
        if w and w[-1][0]==c: w[-1][1]+=1
        else: w.append([c,1])
    return w
def run():
    global i
    while 1:
        assert m.step()==0;i+=1
        if m.mode=='R' and not m.R:
            w=lm()
            if w: return w
def canon(w):
    o=[]
    for c,n in w:
        if o and o[-1][0]==c: o[-1][1]+=n
        else: o.append([c,n])
    return o
def rule(w):
    """the proved rule, where its conditions hold; the list may be cut at any block"""
    for e in (12,9,6,4,3,2,1):
        try: r=proved.phase(*proved.split(w,1<<e))
        except (AssertionError,ValueError): continue
        if type(r) is not str: return canon(proved.join(*r))
def single(w):
    global m
    m=M(words=[['B',3],['x',1]]+[list(q) for q in w],acc=False);return run()
p300,v=load(os.path.join(os.path.dirname(os.path.abspath(__file__)),'start300.txt'));w=run();q=1;both=one=ruled=0
while q<p300:
    small=max(n for c,n in w)<400
    r=rule(w);s=canon(single(w)) if small or r is None else None
    if r and s: assert r==s,(q,w,r,s);both+=1
    elif r: ruled+=1
    else: one+=1;print('phase',q,'by single token rules, largest number',max(n for c,n in w))
    w=r or s;q+=1
print(f'{q} phases: {both} by both, {ruled} by the proved rule only, {one} by single rules only ({i} of them)')
print("the engine's start state at phase",p300,':',w==canon(v))
