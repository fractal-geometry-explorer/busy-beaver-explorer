"""Particle-level simulator (the bounce map on particle words; see README, "Walls meeting walls").

Particle-level simulator for 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE at C-bounces.
Bounce map computed by the TM on a compressed tape (long blocks shortened to M a's; block interiors are never written
by a sweep, so they are tracked by position), plus jumps over 2-bounce periods with identical structure."""
import sys
M = "1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE"
TT = {}
for _i, _g in enumerate(M.split("_")):
    for _r in (0, 1):
        _t = _g[3 * _r:3 * _r + 3]
        TT[(_i, _r)] = None if _t[2] == "-" else (int(_t[0]), 1 if _t[1] == "R" else -1, ord(_t[2]) - 65)
M=12; THR=M
def cells_of(toks):
    cells=[]; marks=[]  # marks: (block index in toks, start cell, compressed len, true len)
    for i,t in enumerate(toks):
        if isinstance(t,int):
            m=t if t<=M else M
            if t>M: marks.append((i,len(cells),m,t))
            cells+=[1,0]*m
        else: cells+=[int(c) for c in t]
    return cells,marks
def tokenize_pos(tape,lo):
    e=len(tape)-1
    while e>lo and tape[e]==0: e-=1
    out=[];pos=[];i=lo
    while i<=e:
        j=i
        while j+1<=e+1 and tape[j]==1 and tape[j+1]==0: j+=2
        if j>i: out.append((j-i)//2); pos.append(i); i=j
        else:
            s=''
            while i<=e and not (tape[i]==1 and tape[i+1]==0): s+=str(tape[i]); i+=1
            out.append(s); pos.append(None)
    return out,pos
def bounce(toks):
    cells,marks=cells_of(toks)
    off=20; tape=[0]*off+cells+[0]*40
    h=off;s=2;lo=h;steps=0
    while True:
        if h>=len(tape)-3: tape+=[0]*40
        r=tape[h]; t=TT[(s,r)]
        if t is None: return 'HALT',None,steps
        w,d,s2=t; tape[h]=w; h+=d; s=s2; steps+=1
        if h<lo:
            lo=h
            if s==2: break
    out,pos=tokenize_pos(tape,lo)
    # map compressed blocks back
    comp=list(out); new=list(out)
    for (i,st,m,n) in marks:
        mid=off+st+m
        found=False
        for j,(t,p) in enumerate(zip(comp,pos)):
            if p is not None and p<=mid<p+2*t:
                new[j]=t+(n-m); found=True; break
        if not found: raise RuntimeError('lost block')
    out=new
    return out,None,steps
def struct(toks):
    return tuple(t if isinstance(t,str) else ('L' if t>THR+4 else t) for t in toks)
def run(nb,log=None,every=None,start=None):
    toks=['0']+[]  # start: run TM from blank until first C-bounce: use known line 5: ".0 1 .00 1"
    toks=start[1] if start else ['0',1,'00',1]  # bounce count as in dec (nb index) -- we count C-bounces
    hist=[]; nbounce=start[0] if start else 1; events=[]
    while nbounce<nb:
        out,_,st=bounce(toks)
        if out=='HALT': return 'HALT',nbounce,toks
        nbounce+=1
        hist.append(toks); hist=hist[-3:]
        toks=out
        if log: log(nbounce,toks)
        if len(hist)>=2:
            a,b_=hist[-2],toks
            if struct(a)==struct(b_) and len(a)==len(b_):
                d=[ (y-x) if isinstance(x,int) else 0 for x,y in zip(a,b_)]
                # verify the middle record too: hist[-1] -> consistency not required for period 2
                ks=[ (x-THR-4)//(-dd) for x,dd in zip(b_,d) if isinstance(x,int) and dd<0]
                k=min(ks) if ks else 0
                k=min(k,(nb-nbounce)//2)
                if k>=1 and any(d):
                    toks=[x+k*dd if isinstance(x,int) else x for x,dd in zip(b_,d)]
                    nbounce+=2*k; hist=[]
    return 'OK',nbounce,toks
