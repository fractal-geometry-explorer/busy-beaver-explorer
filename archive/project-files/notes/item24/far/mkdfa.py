#!/usr/bin/env python3
"""Right-side DFA for FAR from a token grammar.
Tape-order right word (head cell .. right end, then blanks): H (A S)* A   or one of EXTRA
A = (10)^+, H in HS, S in SS.  The DFA reads from the far right (blank) end toward the head.
usage: mkdfa.py MACHINE out.dfa"""
import sys,itertools
HS=['', '0', '00', '000', '001', '0011', '01', '011', '1', '11', '111']
SS=['0','1','11']
EXTRA=['0']
import os
if os.environ.get('HS') is not None: HS=os.environ['HS'].split('|')
if os.environ.get('SS'): SS=os.environ['SS'].split('|')
# NFA on reversed words. states: ints; trans: dict (s,b)->set
trans={}
def add(a,b,c): trans.setdefault((a,b),set()).add(c)
n=[0]
def new(): n[0]+=1; return n[0]
BL=0
add(BL,0,BL)
# after blanks: read reversed A: (01)^+ : '0','1' repeated
# structure: BL -> Aseq -> (S^r -> Aseq)* -> H^r -> END(head side). The head-side end: accept states.
a0=new(); a1=new()   # inside A^r: a0 = read '0' expecting '1'; a1 = read '01' (complete pair), may continue
add(BL,0,a0); add(a0,1,a1); add(a1,0,a0)
# from a1 (A complete) either read S^r then another A, or read H^r and end
acc=set()
def path(start,word,end=None):
    cur=start
    for i,ch in enumerate(word):
        nxt=end if (i==len(word)-1 and end is not None) else new()
        add(cur,int(ch),nxt); cur=nxt
    return cur
for s in SS:
    # S^r then A^r again: A^r begins with '0'
    e=path(a1,s[::-1]) if s else a1
    add(e,0,a0)  # start next A
for h in HS:
    e=path(a1,h[::-1]) if h else a1
    acc.add(e)
for x in EXTRA:
    e=path(BL,x[::-1]); acc.add(e)
acc.add(BL)
# subset construction
def step(S,b):
    out=set()
    for s in S: out|=trans.get((s,b),set())
    return frozenset(out)
S0=frozenset([BL])
while True:
    S1=step(S0,0)|S0
    if S1==S0: break
    S0=S1
assert step(S0,0)==S0, (S0,step(S0,0))
ids={S0:0}; order=[S0]; rows=[]
i=0
while i<len(order):
    S=order[i]; row=[]
    for b in (0,1):
        T=step(S,b)
        if T not in ids: ids[T]=len(order); order.append(T)
        row.append(ids[T])
    rows.append(row); i+=1
with open(sys.argv[2],'w') as f:
    f.write('%s 0 %d\n'%(sys.argv[1],len(rows)))
    for r in rows: f.write('%d %d\n'%tuple(r))
print('dfa states',len(rows),'empty' ,ids.get(frozenset(),None))
