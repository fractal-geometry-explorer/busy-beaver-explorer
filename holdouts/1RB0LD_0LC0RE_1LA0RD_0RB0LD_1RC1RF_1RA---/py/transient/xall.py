"""Crossing table of the overflow cascade: for each overflow whose tape (py/preov.py) has the head in C on the engine
and parses as a chain from there, the states in which the head enters and leaves each region until it is back at
the engine. usage: PREOV=preov.txt python3 xall.py FIRST LAST"""
import sys,collections
from sim import *
from parse import *
agg=collections.Counter(); ex={}; eng=collections.Counter(); used=0
for li in range(int(sys.argv[1]),int(sys.argv[2])):
    tape,p,s,lo,hi=load(li); B0=p
    if s!='C': continue
    r,toks=lparse_tokens(tape,lo,p-2,0)
    if r>4: continue
    used+=1
    bounds={}; e=p-2; kinds=[]
    for tk in toks:
        w=tk.split(':')[1]; bounds[e]=tk; e-=len(w)
    bounds[e]='END'
    seqs=collections.defaultdict(list)
    t=0; ov=None
    while t<3000000:
        c=tape.get(p,0); tr=T[(s,c)]
        if tr is None: print('HALT',li); break
        if tr[0]: tape[p]=1
        else: tape.pop(p,None)
        np_=p+tr[1]; ns=tr[2]; t+=1
        if np_==p-1 and p-1 in bounds: seqs[p-1].append('<'+ns)
        elif np_==p+1 and p in bounds: seqs[p].append('>'+ns)
        if ov is None and np_<lo: ov=t
        p=np_; s=ns
        if ov is not None and p==B0: break
    eng[s]+=1
    for b,tk in bounds.items():
        key=(tk,' '.join(seqs[b])); agg[key]+=1; ex.setdefault(key,li)
print('used',used,'engine arrival states',eng)
for k,v in sorted(agg.items(),key=lambda x:(x[0][0],-x[1])): print(f'{v:6d} {ex[k]:4d} {k[0]:10s} {k[1]}')
