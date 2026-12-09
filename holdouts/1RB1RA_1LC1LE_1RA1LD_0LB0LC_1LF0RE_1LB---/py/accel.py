#!/usr/bin/env python3
"""Exact accelerated simulator for 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB--- (from blank tape).

The run is simulated cell by cell, except for runs of regular ticks.  A tick start is the head in state A on a 1
with 000111 on its left and the digits 0000/0001 of the left counter L further left (lean/Macro.lean, tick).  At a
tick start the right counter W is parsed from the cell after the head: digits 1111/1010 and transparent regions
('<>' = 10111110, and '<1^s>' followed by s digits, an inner counter that a carry crosses unchanged; its cost is found
once by direct simulation of an isolated carry and memoised).  The next N ticks are regular when neither counter's
carry runs past its parsed digits; they are applied with binary arithmetic and the cost
42 + 18 (L carry) + 8 (W ones passed) + cost of the transparent regions passed, per tick (lean/Period.lean, tick2).
Every other step is simulated directly.

usage: accel.py MAXSTEPS [LIMIT [DUMPFILE [SNAPFILE]]]
  prints "EV steps j n W0 x lo y tape-right-of-W0" at the first tick start of every new L length (j = digits + 1),
  stops after LIMIT direct steps without a tick start (dumping the tape), or at MAXSTEPS, or at a halt.
  SNAPFILE gets the full tape at every EV line, to compare with c/snaps.c.
"""
import sys
M = "1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---"
T = {}
for _s, _grp in enumerate(M.split('_')):
    for _r in range(2):
        _t = _grp[3 * _r:3 * _r + 3]
        if _t[2] != '-':
            T[(_s, _r)] = (int(_t[0]), 1 if _t[1] == 'R' else -1, ord(_t[2]) - 65)


def tick(W0cell, Wcells, state=0, maxsteps=10**7):
    """one isolated carry: head in state A on W0, run until the head leaves W0 to the left"""
    tape = dict(enumerate([W0cell] + Wcells)); h = 0; s = state; n = 0
    while h >= 0:
        r = tape.get(h, 0)
        if (s, r) not in T: return ('HALT', n, h, tape)
        w, d, ns = T[(s, r)]; tape[h] = w; h += d; s = ns; n += 1
        if n > maxsteps: return ('LONG', n, h, tape)
    L = max(tape) + 1
    return ("ABCDEF"[s], n, [tape.get(i, 0) for i in range(L)])

TT={}
for (s,r),(w,d,ns) in T.items(): TT[s*2+r]=(w,d,ns)
RC={}
def region_cost(reg):
    if reg in RC: return RC[reg]
    cells=list(reg)+[1,0,1,0]
    r=tick(1,cells,maxsteps=10**8)
    res=None
    if r[0]=='C':
        st,n,out=r
        if out[0]==0 and out[1:1+len(reg)]==list(reg) and out[1+len(reg):1+len(reg)+4]==[1,1,1,1]:
            res=n-11
    RC[reg]=res
    return res
class Sim:
    def __init__(s):
        s.OFF=10000; s.tape=bytearray(20000); s.h=s.OFF; s.st=0; s.steps=0
        s.lo=s.hi=s.OFF; s.halted=False
        s.log=[]
    def step_until_canon(s, maxsteps):
        tape=s.tape;h=s.h;st=s.st;n=0;lo=s.lo;hi=s.hi
        first=True
        while n<maxsteps:
            if st==0 and not first and tape[h]==1 and tape[h-1]==1 and tape[h-2]==1 and tape[h-3]==1 and tape[h-4]==0 and tape[h-5]==0 and tape[h-6]==0:
                s.h=h;s.st=st;s.lo=lo;s.hi=hi
                c=s.canon()
                if c: s.steps+=n; return c
            first=False
            r=tape[h]
            t=TT.get(st*2+r)
            if t is None:
                s.h=h;s.st=st;s.steps+=n+1;s.halted=True;s.lo=lo;s.hi=hi;return None
            tape[h]=t[0];h+=t[1];st=t[2];n+=1
            if h<lo: lo=h
            if h>hi: hi=h
        s.h=h;s.st=st;s.steps+=n;s.lo=lo;s.hi=hi
        return None
    def canon(s):
        # left of head: (0000|0001)^n 000111, head on 1 in state A; n>=1; anything further left is frame
        tape=s.tape;x=s.h
        p=x-6; digs=[]
        while p-4>=s.lo-8:
            q=p-4
            blk=bytes(tape[q:p])
            if blk==b'\x00\x00\x00\x00' or blk==b'\x00\x00\x00\x01':
                digs.append(blk[3]); p=q; continue
            break
        if not digs: return None
        digs.reverse()
        return (p-2,digs)   # p = first cell of first digit; stored as Lstart=p-2 for compatibility
    def wprefix(s):
        # tokens: (1,pos) (0,pos) ('T',cost). '<>' costs 34; '<1^s>' + the next s digits (an inner counter region)
        # is transparent with a cost found by isolated simulation (and checked to leave the region unchanged).
        tape=s.tape;i=s.h+1;toks=[]
        while True:
            c8=bytes(tape[i:i+8])
            if c8==b'\x01\x00\x01\x01\x01\x01\x01\x00': toks.append(('T',34)); i+=8; continue
            c4=c8[:4]
            if c4==b'\x01\x00\x01\x01':
                j=i+4;sn=0
                while bytes(tape[j:j+4])==b'\x01\x01\x01\x01': sn+=1;j+=4
                if sn>=1 and bytes(tape[j:j+4])==b'\x01\x01\x01\x00':
                    j+=4;need=sn
                    while need>0:
                        if bytes(tape[j:j+8])==b'\x01\x00\x01\x01\x01\x01\x01\x00': j+=8; continue
                        q=bytes(tape[j:j+4])
                        if q in (b'\x01\x01\x01\x01',b'\x01\x00\x01\x00'): j+=4; need-=1; continue
                        break
                    if need==0 and j<s.hi:
                        cost=region_cost(bytes(tape[i:j]))
                        if cost is not None:
                            toks.append(('T',cost)); i=j; continue
                break
            if c4==b'\x01\x01\x01\x01' or (c4==b'\x01\x00\x01\x00' and i+4<=s.hi):
                toks.append((1 if c4[1]==1 else 0,i)); i+=4; continue
            break
        while toks and toks[-1][0]=='T': toks.pop()
        return toks
    def jump(s, Lc):
        Lstart,digs=Lc
        nL=len(digs)
        v=0
        for d in digs: v=2*v+d
        toks=s.wprefix()
        act=[t for t in toks if t[0]!='T']
        p=len(act)
        w=0
        for t in reversed(act): w=2*w+t[0]
        # obstacle cost after active digit i (between act[i] and act[i+1])
        ocost=[0]*p;ai=-1;lead=0
        for t in toks:
            if t[0]=='T':
                if ai<0: lead+=t[1]   # crossed by every carry
                else: ocost[ai]+=t[1]
            else: ai+=1
        N=min((1<<nL)-1-v, (1<<p)-1-w)
        if N<=0: return 0
        # cost
        cost=(42+lead)*N
        for i in range(nL):
            fl=((v+N)>>(i+1))-(v>>(i+1))
            cost+=18*fl
        for i in range(p):
            fl=((w+N)>>(i+1))-(w>>(i+1))
            cost+=fl*(8+ocost[i])
        v2=v+N;w2=w+N
        tape=s.tape
        for i in range(nL):
            bit=(v2>>(nL-1-i))&1
            q=Lstart+2+4*i
            tape[q:q+4]=b'\x00\x00\x00\x01' if bit else b'\x00\x00\x00\x00'
        for i,t in enumerate(act):
            bit=(w2>>i)&1
            q=t[1]
            tape[q:q+4]=b'\x01\x01\x01\x01' if bit else b'\x01\x00\x01\x00'
        s.steps+=cost
        return N
def rle(tape,lo,hi,h,st):
    out=[];i=lo
    while i<=hi:
        if i==h: out.append("%s>%d"%("ABCDEF"[st],tape[i]));i+=1;continue
        v=tape[i];j=i
        while j<=hi and j!=h and tape[j]==v: j+=1
        n=j-i;out.append(str(v) if n==1 else "%d^%d"%(v,n));i=j
    return " ".join(out)
if __name__=="__main__":
    maxsteps=int(float(sys.argv[1]))
    LIM=int(float(sys.argv[2])) if len(sys.argv)>2 else 10**8
    DUMP=sys.argv[3] if len(sys.argv)>3 else 'dump.txt'
    SNAPF=open(sys.argv[4],'w') if len(sys.argv)>4 else None
    S=Sim();ticks=0;jumps=0
    c=S.step_until_canon(10**7)
    lastj=None
    while not S.halted and S.steps<maxsteps:
        if c:
            Lstart,digs=c
            jn=len(digs)+1
            if jn!=lastj:
                if SNAPF: SNAPF.write("SNAP %d st=%s head=%d %s\n"%(S.steps,"ABCDEF"[S.st],S.h-S.OFF,''.join(map(str,S.tape[S.lo:S.hi+1])).strip('0')))
                print("EV",S.steps,"j",jn,"W0",S.h-S.OFF,"lo",S.lo-S.OFF,rle(S.tape,S.h+1,S.hi,-1,0),flush=True)
                lastj=jn
            N=S.jump(c);jumps+=1;ticks+=N
        c=S.step_until_canon(LIM)
        if c is None and not S.halted:
            print("noncanon long",S.steps)
            f=open(DUMP,'w');f.write("%s %d %s\n"%("ABCDEF"[S.st],S.h-S.lo,''.join(map(str,S.tape[S.lo:S.hi+1]))));f.close()
            print("DUMP",S.steps,S.lo-S.OFF);break
    if SNAPF: SNAPF.close()
    print("END",S.steps,"halted" if S.halted else "", "jumps",jumps)
