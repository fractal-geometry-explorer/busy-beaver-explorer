#!/usr/bin/env python3
"""FAR DFA (read from far end toward head) for tape-order grammar  H (A S)* A T  0^inf, A=(P)^+.
Refinements: run-length of P capped at K, count of 'breaks' capped at C.
usage: mkdfa5.py MACHINE MIRROR out.dfa  (env HS,SS,TS lists '|'-sep, P, K, C)"""
import sys,os
M,MIR,out=sys.argv[1],sys.argv[2],sys.argv[3]
HS=os.environ['HS'].split('|'); SS=os.environ['SS'].split('|'); TS=os.environ.get('TS','').split('|')
P=os.environ.get('P','10'); K=int(os.environ.get('K','1')); C=int(os.environ.get('C','0'))
trans={}
def add(a,b,c): trans.setdefault((a,b),set()).add(c)
n=[0]
def new(): n[0]+=1; return n[0]
BL=0; add(BL,0,BL)
# reversed reading: blanks, T^r, A^r, (S^r A^r)*, H^r
Pr=P[::-1]
a_in=new(); a_mid=new(); a_out=new()   # A^r = (Pr)^+ : a_in --Pr[0]--> a_mid --Pr[1]--> a_out ; a_out --Pr[0]--> a_mid
add(a_in,int(Pr[0]),a_mid); add(a_mid,int(Pr[1]),a_out); add(a_out,int(Pr[0]),a_mid)
def path(start,word,end):
    cur=start
    if not word: return [cur]
    for i,ch in enumerate(word):
        nx=end if (i==len(word)-1 and end is not None) else new()
        add(cur,int(ch),nx); cur=nx
    return cur
# T^r from BL into a_in: epsilon handled by duplicating edges
def eps_into_ain(start,word):
    # read word then continue as a_in (i.e. the next symbol is Pr[0] to a_mid)
    if not word:
        add(start,int(Pr[0]),a_mid); return
    cur=start
    for ch in word:
        nx=new(); add(cur,int(ch),nx); cur=nx
    add(cur,int(Pr[0]),a_mid)
for t in TS: eps_into_ain(BL,t[::-1])
for s in SS: eps_into_ain(a_out,s[::-1])
for h in HS: path(a_out,h[::-1],None)
def step(S,b):
    o=set()
    for s in S: o|=trans.get((s,b),set())
    return frozenset(o)
S0=frozenset([BL])
while True:
    S1=step(S0,0)|S0
    if S1==S0: break
    S0=S1
def dstep(st,b):
    if st=='SINK': return st
    S,last,cnt,brk=st
    S2=step(S,b)
    if not S2: return 'SINK'
    if last is not None and b==last: brk=min(C,brk+1); cnt=0
    else: cnt=min(K,cnt+1)
    st2=(S2,b,cnt,brk)
    return st2
start=(S0,None,0,0)
ids={start:0}; order=[start]; rows=[]; i=0
while i<len(order):
    st=order[i]; row=[]
    for b in (0,1):
        t=dstep(st,b)
        if st==start and b==0: t=start
        if t not in ids: ids[t]=len(order); order.append(t)
        row.append(ids[t])
    rows.append(row); i+=1
with open(out,'w') as f:
    f.write('%s %s %d\n'%(M,MIR,len(rows)))
    for r in rows: f.write('%d %d\n'%tuple(r))
print('dfa states',len(rows))
