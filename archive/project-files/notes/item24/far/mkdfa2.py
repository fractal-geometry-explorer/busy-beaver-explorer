#!/usr/bin/env python3
"""Right DFA = union over token words (A = (10)^+, other chars literal cells), tape order, then blanks.
usage: mkdfa2.py MACHINE words.txt out.dfa   (words.txt: lines 'count word')"""
import sys
M,wf,out=sys.argv[1:4]
words=[l.split()[-1] for l in open(wf) if l.strip()]
trans={}
def add(a,b,c): trans.setdefault((a,b),set()).add(c)
n=[0]
def new(): n[0]+=1; return n[0]
BL=0; add(BL,0,BL)
# build reversed: read from far end. word tape order w; reversed tokens
for w in words:
    toks=list(w)[::-1]
    cur=BL
    for t in toks:
        if t=='A':
            # reversed (10)^+ = (01)^+
            K=int(__import__("os").environ.get("K","1"))
            for _ in range(K-1):
                p1=new(); p2=new(); add(cur,0,p1); add(p1,1,p2); cur=p2
            x=new(); y=new(); add(cur,0,x); add(x,1,y); add(y,0,x); cur=y
        else:
            nx=new(); add(cur,int(t),nx); cur=nx
def step(S,b):
    out=set()
    for s in S: out|=trans.get((s,b),set())
    return frozenset(out)
S0=frozenset([BL])
while True:
    S1=step(S0,0)|S0
    if S1==S0: break
    S0=S1
assert step(S0,0)==S0
ids={S0:0}; order=[S0]; rows=[]; i=0
while i<len(order):
    S=order[i]; row=[]
    for b in (0,1):
        T=step(S,b)
        if T not in ids: ids[T]=len(order); order.append(T)
        row.append(ids[T])
    rows.append(row); i+=1
# minimize (Moore) - not needed for checking
with open(out,'w') as f:
    f.write('%s 0 %d\n'%(M,len(rows)))
    for r in rows: f.write('%d %d\n'%tuple(r))
print('words',len(words),'dfa states',len(rows),'sink',ids.get(frozenset()))
