#!/usr/bin/env python3
"""Right DFA for FAR: grammar H (A S)* A (A=(10)^+), refined by (a) exact word while read length <= TL,
(b) after that, (subset, run of 01 pairs capped at K, last few cells).  usage: mkdfa3.py MACHINE out.dfa TL K"""
import sys,os
M,out,TL,K=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
HS=os.environ.get('HS','|0|00|000|001|0011|01|011|1|11|111').split('|')
SS=os.environ.get('SS','0|1|11').split('|')
trans={}
def add(a,b,c): trans.setdefault((a,b),set()).add(c)
n=[0]
def new(): n[0]+=1; return n[0]
BL=0; add(BL,0,BL)
a0=new(); a1=new(); add(BL,0,a0); add(a0,1,a1); add(a1,0,a0)
def path(start,word):
    cur=start
    for ch in word:
        nx=new(); add(cur,int(ch),nx); cur=nx
    return cur
for s in SS:
    e=path(a1,s[::-1]); add(e,0,a0)
for h in HS: path(a1,h[::-1])
def step(S,b):
    o=set()
    for s in S: o|=trans.get((s,b),set())
    return frozenset(o)
S0=frozenset([BL])
while True:
    S1=step(S0,0)|S0
    if S1==S0: break
    S0=S1
# DFA state: (subset, exactword or None, run)
C=int(os.environ.get('C','3'))
def dstep(st,b):
    S,w,run=st
    lastc,cnt,brk=run if len(run)==3 else (run[0],run[1],0)
    S2=step(S,b)
    if not S2: return ('SINK',)
    # run of '01' pairs reading reversed (tape '10' pairs): track pattern: last cell and count
    if b==1 and lastc==0: cnt=min(K,cnt+1)
    elif b==0 and lastc==1: pass
    else: cnt=0
    if b==0 and lastc==0: cnt=0
    if b==lastc: brk=min(C,brk+1)
    run2=(b,cnt,brk)
    if w is not None and len(w)<TL: w2=w+str(b)
    else: w2=None
    return (S2,w2,run2)
start=(S0,'',(0,0,0))
# blank start must be fixed point: reading 0 from start -> start? exact word '0'*: treat leading blanks: we normalise: word of only zeros == ''
def norm(st):
    if st[0]=='SINK': return st
    S,w,run=st
    if w is not None and set(w)<= {'0'}: return (S,'',(0,0,0)) if S==S0 else st
    return st
ids={start:0}; order=[start]; rows=[]; i=0
while i<len(order):
    st=order[i]; row=[]
    for b in (0,1):
        t=('SINK',) if st[0]=='SINK' else norm(dstep(st,b))
        if t not in ids: ids[t]=len(order); order.append(t)
        row.append(ids[t])
    rows.append(row); i+=1
assert rows[0][0]==0, rows[0]
with open(out,'w') as f:
    f.write('%s 0 %d\n'%(M,len(rows)))
    for r in rows: f.write('%d %d\n'%tuple(r))
print('dfa states',len(rows))
