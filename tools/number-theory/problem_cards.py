"""The maps of the open-problem cards (problem_cards.json), and checks that each card states its machine exactly.

Each entry of CARDS has the machine, the map exactly as the card states it (step(state) is None at a stop), the
start, and cfg(state): the Turing machine configuration (word, head index, state letter; blank outside the word)
that a state of the map stands for. Two checks against direct simulation of the machine:

  orbit  the first terms of the card's orbit occur, in this order, as exact configurations of the run from blank tape;
  one    for every state of a small domain, the machine started in cfg(s) halts if the card says stop, and otherwise
         reaches cfg(step(s)) first.

The odometer card (r16) samples only some of its operations as configurations, so its orbit check is a
subsequence check instead (all detected visits of the first 3*10^7 steps occur in the orbit in order).

usage: python3 tools/number-theory/problem_cards.py check [card ...]
The Lean theorems named on each card are what make the cards exact for every n; these checks only guard against
transcription errors in the card text.
"""
import re
import sys

# ---- direct simulation ----

def parse(m):
    T={}
    for i,blk in enumerate(m.split('_')):
        for r in range(2):
            t=blk[3*r:3*r+3]
            T[(chr(65+i),r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
    return T

def cfg(word, head, state):
    """word: string of 0/1, head: index into word, state letter."""
    return (word, head, state)

def find_sequence(m, configs, maxsteps=30_000_000, size=1<<22, init=None):
    """Run m from blank; return list of step numbers at which configs (in order) occur exactly
    (tape outside word all zero). Stops at first config not found within maxsteps."""
    T=parse(m)
    tape=bytearray(size); pos=size//2; st='A'; ones=0
    if init:
        w,h,st=init
        for i,ch in enumerate(w): tape[pos+i]=int(ch)
        ones=w.count('1'); pos+=h
    res=[]; i=0
    exp=configs[0] if configs else None
    def prep(c):
        w,h,s=c; return (s, w.count('1'), h, w.encode().translate(bytes.maketrans(b'01',b'\x00\x01')))
    E=prep(exp) if exp else None
    for step in range(maxsteps):
        if E and st==E[0] and ones==E[1]:
            s0=pos-E[2]
            if tape[s0:s0+len(E[3])]==E[3]:
                res.append(step); i+=1
                if i==len(configs): return res
                E=prep(configs[i])
        r=tape[pos]; t=T[(st,r)]
        if t is None: return res+[('HALT',step)]
        w,d,ns=t
        ones+=w-r; tape[pos]=w; pos+=d; st=ns
    return res

def run_from(m, word, head, state, maxsteps=10_000_000, size=1<<22):
    T=parse(m); tape=bytearray(size); base=size//2
    for i,c in enumerate(word): tape[base+i]=int(c)
    pos=base+head; st=state
    for step in range(maxsteps):
        t=T[(st,tape[pos])]
        if t is None: return step
        w,d,ns=t; tape[pos]=w; pos+=d; st=ns
    return None

# ---- the maps ----
def hk(k): return 5*2**k-k-6
def f(n):
    k=0
    while hk(k+1)<=n: k+=1
    if k>=1 and n==hk(k): return None
    return 3*n-10*2**k+3*k+14
"""Each open-problem card: the map as stated on the card (Python), its start, and the TM configuration
that each orbit point stands for, so the statement can be checked against direct simulation."""

def v2(D):
    v=0
    while D%2==0: D//=2; v+=1
    return v, D

CARDS = {}

# ---- f-family (ranks 4, 5, 6) -------------------------------------------------------------
CARDS['f0'] = dict(m='1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE', step=f, start=4,
    cfg=lambda n: ('10'*n+'0', 2*n, 'A'))
CARDS['f2'] = dict(m='1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE', step=f, start=10,
    cfg=lambda n: ('10'+'1'*(2*n+2), 0, 'D'))
CARDS['f1'] = dict(m='1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE', step=f, start=1,
    cfg=lambda n: ('0'+'10'*n+'1', 0, 'C'))

# ---- rank 19, BMO 1: W(p,0,r) = (10)^p 0 1^r E> -------------------------------------------
def r19(s):
    p,r=s
    if r==p+1: return None
    if r>=p+2: return (2*p+2, r-p-1)
    if r==p: return (2, 4*p+1)
    return (p-r, 4*r+2)
CARDS['r19'] = dict(m='1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE', step=r19, start=(2,1),
    cfg=lambda s: ('10'*s[0]+'0'+'1'*s[1]+'0', 2*s[0]+1+s[1], 'E'))

# ---- rank 20: P(u,v), Q(u,v) ---------------------------------------------------------------
def r20(s):
    k,u,v=s
    if u==v or u==v+1: return None
    if u<v: return (k, 3*u+(2 if k=='P' else 3), v-u-1)
    return ('Q' if k=='P' else 'P', 3*v+(3 if k=='P' else 5), u-v-2)
CARDS['r20'] = dict(m='1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD', step=r20, start=('P',3,0),
    cfg=lambda s: ('0110'+('110' if s[0]=='Q' else '')+'1'*(2*s[1])+'0'+'1'*(2*s[2]), 0, 'C'))

# ---- rank 21: R1(i,j), R2(i,j) = 1^(2i) 0 1^(2j) 0 11 [0 11] B> ----------------------------------
def r21(s):
    i,j,J=s   # J=0: R1, J=1: R2
    if i==j or i+1==j: return None
    if i>=j+2: return (i-j-1, 3*j+2+J, J)
    if i==j+1: return (3*j, 3, 1) if J==0 else (3*j+3, 1, 0)
    if i+2==j: return (3*j-3, 1, 0) if J==0 else (3*j-3, 3, 1)
    return (j-i-2, 3*i+3+2*J, 1-J)
CARDS['r21'] = dict(m='1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE', step=r21, start=(3,1,0),
    cfg=lambda s: ('1'*(2*s[0])+'0'+'1'*(2*s[1])+'011'+('011' if s[2] else '')+'0',
                   2*s[0]+1+2*s[1]+3+3*s[2], 'B'))

# ---- rank 18: K[a,c] = A>0 1^a 0 1^c ---------------------------------------------------------
def r18(s):
    a,c=s; d=c-a
    if c%2==0:
        if d in (10,12): return None
        return (a-c+12, 3*c-6) if d<=8 else (c-a-10, 3*a+27)
    if d in (-1,-3): return None
    return (a-c-1, 3*c+6) if d<=-5 else (c-a+3, 3*a)
CARDS['r18'] = dict(m='1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA', step=r18, start=(74,30),
    cfg=lambda s: ('0'+'1'*s[0]+'0'+'1'*s[1], 0, 'A'))

# ---- rank 28: R(n,m) = A> 0 11 (01)^n 0 11 (01)^m ; Z(k) = A> 0 11 (01)^k ------------------------
# card form: a = n+4, a -> 3*ceil(a/2); counter c = m+1: +2 on even a, -1 on odd a; halt when odd a meets c = 0
def r28(s):
    a,c=s
    if a%2==1 and c==0: return None
    return (3*((a+1)//2), c+2 if a%2==0 else c-1)
def cfg28(s):
    a,c=s; n=a-4; m=c-1
    if m==-1: return ('011'+'01'*(n+1), 0, 'A')    # Z(n+1)
    return ('011'+'01'*n+'011'+'01'*m, 0, 'A')
CARDS['r28'] = dict(m='1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA', step=r28, start=(4,0), cfg=cfg28)

# ---- rank 29: E(m,k) = D> 110 (10)^m (110)^k ---------------------------------------------------
def r29(s):
    m,k=s; t,r=divmod(m,3)
    if r==2 and k==0: return None
    if r==0: return (4*t+4, max(k-1,0))
    return (4*t+4+(r==2), k+1)
CARDS['r29'] = dict(m='1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC', step=r29, start=(8,1),
    cfg=lambda s: ('110'+'10'*s[0]+'110'*s[1], 0, 'D'))

# domains of small states for the one-step check (each state: halt iff step(state) is None)
import itertools
CARDS['f0']['dom'] = CARDS['f1']['dom'] = CARDS['f2']['dom'] = list(range(0, 160))
CARDS['r19']['dom'] = [(p,r) for p in range(1,14) for r in range(1,30)]
CARDS['r20']['dom'] = [(k,u,v) for k in 'PQ' for u in range(2,16) for v in range(0,14)]
CARDS['r21']['dom'] = [(i,j,J) for i in range(1,14) for j in range(1,14) for J in (0,1)]
CARDS['r18']['dom'] = [(a,c) for a in range(4,40,2) for c in range(3,40,3)]
CARDS['r28']['dom'] = [(a,c) for a in range(4,40) for c in range(0,8)]
CARDS['r29']['dom'] = [(m,k) for m in range(1,40) for k in range(0,8)]

# ---- rank 23 (Doucette, base 2): S(p,r) = D> 1^p 0 1^r ------------------------------------------
def r23(s):
    p,r=s
    if p==1: return None
    if p==3: return (r+5, 2 if r%2 else 1)
    if p%2==0: k=(p-2)//2; return (3*k+r+4, 1)
    m=(p-1)//2; return (m-1, m+r+3)
CARDS['r23'] = dict(m='1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC', step=r23, start=(2,2),
    cfg=lambda s: ('1'*s[0]+'0'+'1'*s[1], 0, 'D'), N=12,
    dom=[(p,r) for p in range(1,30) for r in range(1,12)])

# ---- rank 24: A(b,c) = E> 0 1^b 0 1^c   (P(n) = 1^n B> eliminated: P(n) -> A(n-1, 2)) ----------
def r24(s):
    b,c=s
    if b==1: return None
    if b>=3 and b%2==1: i=(b-3)//2; return (i, c+i+4)
    if b>=2: i=(b-2)//2; return (c+3*i+4, 2)
    if c%2==0: return (c+1, 2)
    return (c+1, 1)
CARDS['r24'] = dict(m='1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB', step=r24, start=(0,2),
    cfg=lambda s: ('0'+'1'*s[0]+'0'+'1'*s[1], 0, 'E'), N=12,
    dom=[(b,c) for b in range(0,30) for c in range(1,12)])

# ---- rank 25: K(p,q) = A> 0 1^p 0 1^q ------------------------------------------------------------
def r25(s):
    p,q=s
    if p==1: return None
    if p==0: return (2, q-1)
    if p%2==1: k=(p-3)//2; return (k, q+k+4)
    k=(p-2)//2; return (3*k+3+q, 1)
CARDS['r25'] = dict(m='1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE', step=r25, start=(0,2),
    cfg=lambda s: ('0'+'1'*s[0]+'0'+'1'*s[1], 0, 'A'), N=12,
    dom=[(p,q) for p in range(0,30) for q in range(1,12)])

# ---- rank 26 (Doucette, base 3): S(p,r) = C> 1^p 0 1^r ------------------------------------------
def r26(s):
    p,r=s
    if p==1: return (r+4, 1)
    if p==2:
        if r%3==0: return None
        return (r+5, 1) if r%3==1 else (r+3, 2)
    k,ro=divmod(p-3,3)
    if ro==0: return (4*k+r+6, 1)
    if ro==1: return (4*k+r+8, 1)
    return (k+1, 2*k+r+5)
CARDS['r26'] = dict(m='1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB', step=r26, start=(3,1),
    cfg=lambda s: ('1'*s[0]+'0'+'1'*s[1], 0, 'C'), N=12,
    dom=[(p,r) for p in range(1,30) for r in range(1,12)])

# ---- rank 27 Space Needle: X(b,c) = A> 0 1^b 0 0 1^c --------------------------------------------
def r27(s):
    b,c=s
    if b==1: return None
    if b==0: return (c+2, 1)
    if b%2==0: k=(b-2)//2; return (5*k+c+7, 1)
    k=(b-3)//2; return (k, k+c+4)
CARDS['r27'] = dict(m='1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD', step=r27, start=(3,1),
    cfg=lambda s: ('0'+'1'*s[0]+'00'+'1'*s[1], 0, 'A'), N=12,
    dom=[(b,c) for b in range(0,30) for c in range(1,12)])

# ---- rank 37: X(a,b,c) = D> 0 0 1^a 0 1^b (01)^c -------------------------------------------------
def r37(s):
    a,b,c=s
    if a>=4: return (a-2, b+3, c)
    if a==3: return (1, b+3, c)
    if a==1:
        if b>=3: return (b+1, 4, c-1) if c>=1 else (b+1, 3, 0)
        if b==1 and c>=1: return (2, 4, c-1)
        raise ValueError(s)
    if a==2:
        if c>=3: return (b+6, 4, c-3)
        if c==2: return (b+6, 3, 0)
        if c==1: return (b+5, 3, 0)
        if b%2==0: return (1, 1, b//2+1)
        return None
    raise ValueError(s)
CARDS['r37'] = dict(m='1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA', step=r37, start=(1,1,4),
    cfg=lambda s: ('00'+'1'*s[0]+'0'+'1'*s[1]+'01'*s[2], 0, 'D'), N=40,
    dom=[(a,b,c) for a in range(1,14) for b in range(1,12) for c in range(0,8) if not (a==1 and (b==2 or (b==1 and c==0)))])

# ---- rank 40: X(a,b,c,k) = E> 0 1^a 0 1 0 1^b (01)^c (11101)^k 1 -------------------------------
def r40(s):
    a,b,c,k=s
    if c>=1 and a>=4: return (a-2,b+3,c,k)
    if c>=1 and a==3: return (1,b+3,c,k)
    if c>=1 and a==2: return (0,b+3,c,k)
    if c>=3 and a==1 and b>=3: return (b,7,c-2,k)
    if c>=3 and a==0 and b>=3: return (b-1,7,c-2,k)
    if c>=3 and a==1 and b==1: return (2,4,c-1,k)
    if c==1 and a==1 and b>=3 and b%2: return (2,1,(b-1)//2,k+1)
    if c==1 and a==1 and b>=2 and b%2==0: return None
    if c==1 and a==0 and b>=10 and b%2==0: return (5,4,b//2-3,k+1)
    if c==1 and a==0 and b>=5 and b%2: return (1,1,(b-1)//2,k+1)
    raise ValueError(s)
CARDS['r40'] = dict(m='1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE', step=r40, start=(15,7,7,1),
    cfg=lambda s: ('0'+'1'*s[0]+'010'+'1'*s[1]+'01'*s[2]+'11101'*s[3]+'1', 0, 'E'), N=30)
CARDS['r27']['N']=9

# ---- rank 16 odometer: (c,u,v); visits S(c,a,b) = (10)^c 1^a 0 (10)^b 1 B> with u = b+1, v = a/2+b+2 ----
def r16(s):
    c,u,v=s
    if 2*u<v: return (c,2*u,v+1)
    if c>=1:
        return (c-1,1,v+2) if 2*u==v else (c-1,2*u-v,v+1)
    if 2*u==v: return None
    w=2*u-v
    return (2*(v-u-1), w, w+3)
def cfg16(s):
    c,u,v=s; b=u-1; a=2*(v-b-2)
    return ('10'*c+'1'*a+'0'+'10'*b+'1'+'0', 2*c+a+1+2*b+1, 'B')
CARDS['r16'] = dict(m='1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC', step=r16, start=(0,2,5), cfg=cfg16, N=10)


def orbit(c, N):
    x = c['start']; out = [x]
    for _ in range(N):
        x = c['step'](x)
        if x is None:
            break
        out.append(x)
    return out


def check_orbit(name):
    c = CARDS[name]
    if name == 'r16':
        return check_r16()
    o = orbit(c, c.get('N', 8))
    r = find_sequence(c['m'], [c['cfg'](x) for x in o], maxsteps=c.get('maxsteps', 40_000_000))
    ok = len(r) == len(o) and all(isinstance(z, int) for z in r)
    return ok, f"{len(o)} orbit terms found at steps {r[:4]}..."


def check_one(name):
    c = CARDS[name]; bad = []; nh = 0
    for s in c.get('dom', []):
        t = c['step'](s)
        if t is None:
            nh += 1
            if run_from(c['m'], *c['cfg'](s), maxsteps=2_000_000) is None:
                bad.append(s)
        else:
            r = find_sequence(c['m'], [c['cfg'](t)], maxsteps=5_000_000, init=c['cfg'](s))
            if not (len(r) == 1 and isinstance(r[0], int)):
                bad.append(s)
    return not bad, f"{len(c.get('dom', []))} states ({nh} stops), {len(bad)} wrong {bad[:3]}"


def check_r16():
    m = CARDS['r16']['m']
    T = parse(m); N = 1 << 16; tape = bytearray(N); pos = N // 2; st = 'A'; hi = pos; lo = pos
    pat = re.compile(r'^((?:10)*?)(1*)0((?:10)*)1$')
    vis = []
    for step in range(30_000_000):
        if st == 'B' and pos > hi:
            s = bytes(tape[lo:hi + 1]).decode('latin1').translate(str.maketrans('\x00\x01', '01')).strip('0')
            mm = pat.match(s)
            if mm:
                c = len(mm.group(1)) // 2; a = len(mm.group(2)); b = len(mm.group(3)) // 2
                vis.append((c, b + 1, a // 2 + b + 2))
        t = T[(st, tape[pos])]
        if t is None:
            return False, 'halted'
        w, d, ns = t; tape[pos] = w; pos += d; st = ns; lo = min(lo, pos)
        if w == 1:
            hi = max(hi, pos - d)
    vis = vis[1:]
    s = CARDS['r16']['start']; i = 0; ops = 0
    while i < len(vis) and ops < 10 ** 7:
        if s == vis[i]:
            i += 1
        s = r16(s); ops += 1
    return i == len(vis), f"{i} of {len(vis)} visits found in order in the first {ops} operations"


if __name__ == '__main__':
    if len(sys.argv) < 2 or sys.argv[1] != 'check':
        print(__doc__); sys.exit(0)
    names = sys.argv[2:] or list(CARDS)
    fail = 0
    for n in names:
        for kind, fn in (('orbit', check_orbit), ('one', check_one)):
            if kind == 'one' and not CARDS[n].get('dom'):
                continue
            ok, msg = fn(n)
            fail += not ok
            print(f"{n:4} {kind:5} {'ok ' if ok else 'FAIL'} {msg}", flush=True)
    sys.exit(1 if fail else 0)
