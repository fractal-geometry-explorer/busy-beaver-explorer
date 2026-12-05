"""The two counters of 1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF (T), read off at the start of each epoch.

An epoch starts when F reaches the left end of the tape over the run 1^n (n = 3k+1); see epochs.py.  Inside an
epoch the run is a sequence of *counts*.  Each count the head comes to cell B = n+5 (cell 0 = the head at the
epoch start) from the right, alternately in D and in F; we call the D arrivals *events*.  Between two events
two numbers go up by exactly 1:

  * L, the left counter: m = k-2 binary digits written 000/111 in cells 0..3m-1, most significant first;
    it is 0 at the first event of an epoch and the epoch ends after 2^m events, when L is all ones;
  * Z, the right counter, to the right of the middle registers: least significant digit nearest the engine,
    made of base-4 digits written as 4-cell words (1011 = 0, 1101 = 1, 1010 = 2, 1100 = 3) and single-cell
    bits (cell 0 = 1, cell 1 = 0), possibly with unchanged gaps between digits.  Z is NOT reset at the end of an
    epoch: it goes on counting, so it grows by 2^m per epoch.

`probe` finds Z's digits by asking the machine: it sets every digit found so far to its largest value, runs one
count, and reads which cells the carry changed; it stops where a carry no longer parses as a digit (the end of
the binary part).  `table` prints, for each epoch start in the output of `tmrun T STEPS at F L K`, the number of
events of the epoch (2^m), Z's digits, value and capacity, and which counter runs out first.  When Z runs out
first, its carry goes into the middle of the tape (the runs of 1s there change) and the steps per count change:
that is a stretch boundary.

Trust level: trusted computation (C simulation through c/seg.c, parsed in Python); observations, not proofs.

usage: gcc -O2 -o /tmp/seg c/seg.c
       ./tmrun T 100000000000 at F L 100000 > fl.txt
       SEG=/tmp/seg python3 py/counters.py table fl.txt
"""
import os
import re
import subprocess
import sys

SEG = os.environ.get("SEG", "./seg")
CODE = {"1011": 0, "1101": 1, "1010": 2, "1100": 3}
INV = {v: k for k, v in CODE.items()}


def expand(toks):
    out = ""
    for tk in toks:
        if "^" in tk:
            a, b = tk.split("^")
            out += a * int(b)
        else:
            out += tk
    return out


def epochs(path):
    """(step, n, rest) for each line 'STEP F>0 1^n rest' of tmrun ... at F L."""
    res = []
    for line in open(path):
        p = line.split()
        if len(p) > 2 and p[1] == "F>0":
            r = expand(p[2:])
            n = len(re.match("1*", r).group())
            res.append((int(p[0]), n, r[n:]))
    return res

MAXC={'w':'1100','b':'0'}; MINC={'w':'1011','b':'1'}
def seg(tape,org,head,state,B,maxev,maxsteps=10**13,quiet=1):
    o=subprocess.run([SEG,tape,str(org),str(head),state,str(B),str(maxev),str(maxsteps),str(quiet)],capture_output=True,text=True).stdout.split()
    return o  # kind steps state head org tape
class Cfg:
    def __init__(s,tape,org): s.tape=tape; s.org=org
    def get(s,c): i=c-s.org; return s.tape[i] if 0<=i<len(s.tape) else '0'
    def norm(s,lo,hi):
        # return copy covering [lo,hi]
        pre='0'*max(0,s.org-lo); t=pre+s.tape; org=min(lo,s.org)
        t=t+'0'*max(0,hi-(org+len(t)-1)); return Cfg(t,org)
    def setc(s,c,v):
        s2=s.norm(c,c); i=c-s2.org; s2.tape=s2.tape[:i]+v+s2.tape[i+len(v):]; return s2
    def seg(s,c,w): return ''.join(s.get(x) for x in range(c,c+w))
def count(X,B,maxsteps=10**9):
    """from D event X (head B state D) to the next D event; returns (Cfg, steps) or (None,kind,...)"""
    o=seg(X.tape,X.org,B,'D',B,1,maxsteps)
    tot=0
    if o[0]!='EV': return None,o
    tot+=int(o[1])
    if o[2]=='D': return Cfg(o[5],int(o[4])),tot
    o2=seg(o[5],int(o[4]),int(o[3]),o[2],B,1,maxsteps)
    if o2[0]!='EV' or o2[2]!='D': return None,o2
    return Cfg(o2[5],int(o2[4])),tot+int(o2[1])
def digval(X,d):
    t,p=d
    if t=='b': return 1 if X.get(p)=='0' else 0
    return CODE.get(X.seg(p,4))
def dmax(d): return 1 if d[0]=='b' else 3
def dbits(d): return 1 if d[0]=='b' else 2
def parse_chain(b,a,p,end):
    """b,a: Cfg before/after; parse digits from cell p: max->min* then v->v+1. returns list or None"""
    out=[]
    while p<=end+4:
        opts=[]
        w=b.seg(p,4)
        if w in CODE and a.seg(p,4) in CODE and a.seg(p,4)!=w: opts.append(('w',p))
        if b.get(p) in '01' and a.get(p)!=b.get(p): opts.append(('b',p))
        if not opts: return None
        ok=None
        for d in opts:
            vb=digval(b,d); va=digval(a,d)
            if vb==dmax(d) and va==0:
                rest=parse_chain(b,a,p+(1 if d[0]=='b' else 4),end)
                if rest is not None: return [d]+rest
            elif va==vb+1:
                # final digit: nothing changed beyond
                q=p+(1 if d[0]=='b' else 4)
                if all(b.get(c)==a.get(c) for c in range(q,end+1)): return [d]
        return None
    return None
def writez(X,digits,z):
    for d in digits:
        nb=dbits(d); v=z&((1<<nb)-1); z>>=nb
        X=X.setc(d[1], ('0' if v else '1') if d[0]=='b' else INV[v])
    return X,z  # z leftover = overflow
def readz(X,digits):
    z=0;sh=0
    for d in digits:
        v=digval(X,d)
        if v is None: return None
        z|=v<<sh; sh+=dbits(d)
    return z
def probe(X,B,zlo,maxdig=200):
    digits=[]; first=True
    while len(digits)<maxdig:
        Xp=X
        for d in digits: Xp=Xp.setc(d[1],MAXC[d[0]])
        r=count(Xp,B,maxsteps=10**8)
        if r[0] is None: return digits,'fail'
        X1=r[0]
        lo=min(Xp.org,X1.org); hi=max(Xp.org+len(Xp.tape),X1.org+len(X1.tape))
        ch=[c for c in range(max(lo,zlo),hi) if Xp.get(c)!=X1.get(c)]
        known=set()
        for d in digits: known|=set(range(d[1],d[1]+(1 if d[0]=='b' else 4)))
        new=[c for c in ch if c not in known]
        if not new: return digits,'nochange'
        start=digits[-1][1]+(1 if digits[-1][0]=='b' else 4) if digits else None
        cands=([start] if start is not None else [])+([new[0]-1,new[0]-2,new[0],new[0]-3] if start is None or new[0]>start else [])
        got=None
        for p in cands:
            if p is None: continue
            if start is not None and p>start and any(Xp.get(c)!=X1.get(c) for c in range(start,p)): continue
            ch2=parse_chain(Xp,X1,p,max(new))
            if ch2: got=ch2; break
        if not got: return digits,('noparse',new[:10])
        digits+=got
    return digits,'max'


def table(path):
    E = epochs(path)
    for i, (t, n, R) in enumerate(E):
        if n % 3 != 1 or n < 10:
            continue
        B = n + 5
        m = (n - 1) // 3 - 2
        o = seg("0" + "1" * n + R, 0, 0, "F", B, 1)
        if o[0] != "EV" or o[2] != "D":
            print(t, n, "first arrival not in D:", o[:3])
            continue
        X = Cfg(o[5], int(o[4]))
        digits, why = probe(X, B, B + 8)
        z = readz(X, digits)
        cb = sum(map(dbits, digits))
        nxt = E[i + 1][1] if i + 1 < len(E) else None
        room = 2 ** cb - z if z is not None else None
        first = "Z" if room is not None and room <= 2 ** m else "L"
        print(f"{t:>13} n={n:3d} events={2 ** m:>10} Z={''.join(d[0] for d in digits):>16} z={z} "
              f"cap=2^{cb} room={room} -> {first} runs out first; next n={nxt}")


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "table":
        table(sys.argv[2])
    else:
        print(__doc__)
