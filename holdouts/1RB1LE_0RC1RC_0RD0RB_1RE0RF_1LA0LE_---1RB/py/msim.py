"""Exact accelerated simulator for 1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB.

The tape is kept as literal cells and runs of `10`, `11`, `00`; a run is crossed in one move by a shift rule
(`bbtools.symtm`), and a countdown is jumped k rounds at a time in closed form, on each of its three kinds of fuel:

  blank  L 0 0 1 (10)^(a+k) 0 0 (10)^b 1 E> 0^inf                ->  L (11)^k 0 0 1 (10)^a 0 0 (10)^(b+3k) 1 E>
  gap    L 0 0 1 (10)^(a+k) 0 0 (10)^b A> 1 1 0^(6k) R            ->  L (11)^k 0 0 1 (10)^a 0 0 (10)^(b+3k) A> 1 1 R
  ones   L 0 0 1 (10)^(a+k) 0 0 (10)^(b+1) E> 1 0 1 (11)^k R       ->  L (11)^k 0 0 1 (10)^a 0 0 (10)^(b+1+k) E> 1 0 1 R

These are `blank_jump`, `gap_jump`, `ones_jump` of `lean/Refill.lean` (proved for every k, a, b and all L, R),
with the step counts `k (4a + 8b + 30) + 14 k^2 - 10 k` (blank, gap) and `k (4a + 8b + 30) + 6 k^2 - 2 k` (ones).

usage:
  python3 msim.py epochs STEPS     the countdowns that start at the blank right end (the epochs), up to STEPS
  python3 msim.py check STEPS      compare with tools/c/tmrun.c (./tmrun or $TMRUN) at every visit of the right
                                   end that the accelerated run stops at, up to STEPS (keep STEPS <= 1e8)
  python3 msim.py ones STEPS       step count and number of 1s at the first visit after STEPS (compare with
                                   `tmrun MACHINE STEPS`, which prints the number of 1s)
"""
import os, sys, re
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/py"))
from bbtools.symtm import Config, Rep, Lin, Blank, Halted, step as symstep, try_cross, try_rotate
from bbtools.machine import Machine
M=Machine.parse("1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB")
W={'10':(1,0),'11':(1,1),'00':(0,0)}
RX=re.compile(r'(?P<t>(?:10){3,})|(?P<o>(?:11){3,})|(?P<z>(?:00){3,})')
def _rot(ws, n):
    """a repeat (ws)^n with ws a rotation of u^k, u a 2-cell word of W, as  pre (w2)^m post  (n large)"""
    if n < 4 or len(ws) % 2: return None
    for u in W:
        k = len(ws) // 2
        for sh in range(len(ws)):
            if (u * k)[sh:] + (u * k)[:sh] == ws:
                # ws^n = (rotation by sh of u^(kn)) = u[sh%2:]...: write the cells as  ws[:j] + (w2)^m + rest
                j = (2 - sh % 2) % 2
                w2 = (ws * 2)[j:j + 2]
                total = len(ws) * n
                m = (total - j) // 2
                post_len = total - j - 2 * m
                cells_post = (ws * 2)[(j + 2 * m) % len(ws):][:post_len] if post_len else ''
                return ws[:j], w2, m, cells_post
    return None

def items(seq):
    """tokens -> list of str / (w,n)"""
    out=[]
    for t in seq:
        if isinstance(t,int):
            if out and isinstance(out[-1],str): out[-1]+=str(t)
            else: out.append(str(t))
        elif isinstance(t,Rep):
            n=t.n.k; ws=''.join(map(str,t.word))
            if ws in W:
                if out and isinstance(out[-1],tuple) and out[-1][0]==ws: out[-1]=(ws,out[-1][1]+n)
                else: out.append((ws,n))
            else:
                r=_rot(ws,n)
                if r is not None:
                    pre,w2,m,post=r
                    for piece in ([pre] if pre else [])+[(w2,m)]+([post] if post else []):
                        if isinstance(piece,str):
                            if out and isinstance(out[-1],str): out[-1]+=piece
                            else: out.append(piece)
                        elif out and isinstance(out[-1],tuple) and out[-1][0]==w2: out[-1]=(w2,out[-1][1]+m)
                        else: out.append(piece)
                    continue
                s=ws*n
                if out and isinstance(out[-1],str): out[-1]+=s
                else: out.append(s)
        else: raise ValueError(t)
    # extract runs from strings
    res=[]
    for it in out:
        if isinstance(it,str):
            pos=0
            for m in RX.finditer(it):
                if m.start()>pos: res.append(it[pos:m.start()])
                x=m.group(0); res.append((x[:2],len(x)//2)); pos=m.end()
            if pos<len(it): res.append(it[pos:])
        else: res.append(it)
    # absorb literal copies next to runs, merge
    ch=True
    while ch:
        ch=False; r2=[]
        for it in res:
            if it=='' : ch=True; continue
            if r2 and isinstance(it,tuple) and isinstance(r2[-1],tuple) and r2[-1][0]==it[0]:
                r2[-1]=(it[0],r2[-1][1]+it[1]); ch=True
            elif r2 and isinstance(it,str) and isinstance(r2[-1],str): r2[-1]+=it; ch=True
            else: r2.append(it)
        res=r2
        for i,it in enumerate(res):
            if isinstance(it,tuple):
                w=it[0]
                if i>0 and isinstance(res[i-1],str) and res[i-1].endswith(w):
                    res[i-1]=res[i-1][:-2]; res[i]=(w,it[1]+1); ch=True; break
                if i+1<len(res) and isinstance(res[i+1],str) and res[i+1].startswith(w):
                    res[i+1]=res[i+1][2:]; res[i]=(w,it[1]+1); ch=True; break
    return res
def totoks(its):
    out=[]
    for it in its:
        if isinstance(it,str): out.extend(int(c) for c in it)
        else: out.append(Rep(W[it[0]],Lin(it[1])))
    return out
def norm(cfg):
    L=cfg.left; R=cfg.right
    assert isinstance(L[0],Blank) and isinstance(R[-1],Blank)
    li=items(L[1:]); ri=items(R[:-1])
    if li and isinstance(li[0],str):
        li[0]=li[0].lstrip('0')
        if li[0]=='': li.pop(0)
    if ri and isinstance(ri[-1],str):
        ri[-1]=ri[-1].rstrip('0')
        if ri[-1]=='': ri.pop()
    if ri and isinstance(ri[-1],tuple) and ri[-1][0]=='00': ri.pop()
    cfg.left=[Blank()]+totoks(li); cfg.right=totoks(ri)+[Blank()]
    return li,ri
def show_items(li):
    return ' '.join(x if isinstance(x,str) else '(%s)^%d'%x for x in li)

class Sim:
    def __init__(self):
        self.c=Config([Blank()],0,[Blank()],0)
        self.steps=0; self.visits=0; self.jumps=0; self.moves=0
    def move(self):
        c=self.c
        x=try_cross(M,c)
        if x is None:
            c2=c.copy(); rot=try_rotate(c2)
            if rot is not None:
                x=try_cross(M,c2)
                if x is not None: self.c=c=c2
        if x is None:
            symstep(M,c)
        self.moves+=1
        st=c.steps.k; c.steps=Lin(0); self.steps+=st
        if c.state==4 and c.right==[Blank()] and isinstance(c.left[-1],int) and c.left[-1]==1:
            self.visits+=1; return 'visit'
        return None

class Rd:
    """reads the left side leftwards (from the head) or the right side rightwards, in cells, with O(1) counting of
    aligned runs. items: list of str / (w,n) in tape order. direction -1: start at the end."""
    def __init__(self, its, d):
        self.d=d
        seq = list(reversed(its)) if d<0 else list(its)
        self.q=[]  # list of [kind, data]: ('s', str in read order) or ('r', word in read order, n)
        for it in seq:
            if isinstance(it,str): self.q.append(['s', it[::-1] if d<0 else it])
            else: self.q.append(['r', it[0][::-1] if d<0 else it[0], it[1]])
        self.i=0; self.off=0  # off: position in current item (chars for 's', chars into current copy for 'r')
    def _cur(self):
        while self.i<len(self.q):
            k=self.q[self.i]
            if k[0]=='s':
                if self.off<len(k[1]): return k
            else:
                if k[2]>0: return k
            self.i+=1; self.off=0
        return None
    def peek(self):
        k=self._cur()
        if k is None: return None
        if k[0]=='s': return k[1][self.off]
        return k[1][self.off]
    def adv(self):
        k=self._cur()
        if k[0]=='s': self.off+=1
        else:
            self.off+=1
            if self.off==len(k[1]): self.off=0; k[2]-=1
    def lit(self, s):
        for ch in s:
            if self.peek()!=ch: return False
            self.adv()
        return True
    def runs(self, w, maxn=None):
        """count copies of w (in read order) and consume them"""
        n=0
        while True:
            if maxn is not None and n>=maxn: return n
            k=self._cur()
            if k is None: return n
            if k[0]=='r' and self.off==0 and k[1]==w:
                take=k[2] if maxn is None else min(k[2],maxn-n)
                k[2]-=take; n+=take; continue
            # char level
            save=(self.i,self.off,[list(x) for x in self.q[self.i:self.i+2]])
            ok=True
            for ch in w:
                if self.peek()!=ch: ok=False; break
                self.adv()
            if not ok:
                self.i,self.off=save[0],save[1]
                self.q[save[0]:save[0]+len(save[2])]=save[2]
                return n
            n+=1

def rd_rest(r):
    """the unread items of a leftward reader, in tape order"""
    out=[]
    for idx in range(len(r.q)-1, r.i-1, -1):
        k=r.q[idx]
        if k[0]=='s':
            s=k[1][r.off:] if idx==r.i else k[1]
            if s: out.append(s[::-1])
        else:
            n=k[2]
            if idx==r.i and r.off>0:
                # partial copy consumed: rest of current copy is k[1][r.off:], then n-1 more copies
                part=k[1][r.off:]
                if n-1>0: out.append((k[1][::-1],n-1))
                out.append(part[::-1])
            elif n>0: out.append((k[1][::-1],n))
    return out

def match_unit_tail(li, trailing1):
    """left items end with  0 0 1 (10)^A 0 0 (10)^b [1]; returns (rest, A, b) or None"""
    r=Rd([x if isinstance(x,str) else (x[0],x[1]) for x in li],-1)
    if trailing1 and not r.lit('1'): return None
    b=r.runs('01')
    if not r.lit('00'): return None
    A=r.runs('01')
    if A<1 or not r.lit('100'): return None
    return rd_rest(r), A, b

def right_count(ri, w, start_lit):
    r=Rd(ri,1)
    if not r.lit(start_lit): return None
    n=r.runs(w)
    return n, r

LOG = None   # optional hook LOG(kind, steps, A, b, fuel, k) called before a gap or ones jump (py/margins.py)

def jump(sim):
    c=sim.c
    st=c.state
    r=c.right
    kind=None
    if st==4 and r==[Blank()]: kind='blank'
    elif st==0 and len(r)>2 and r[0]==1 and r[1]==1: kind='gap'
    elif st==4 and len(r)>2 and r[0]==1 and r[1]==0: kind='ones'
    else: return False
    K=60
    if _FORCE_FULL:
        li,ri=norm(c); lhead=[Blank()]; rtail=[Blank()]
    else:
        if len(c.left)>K+1: lhead=c.left[:-K]; li=items(c.left[-K:])
        else:
            lhead=[Blank()]; li=items(c.left[1:])
        if len(c.right)>K+1: rtail=c.right[K:]; ri=items(c.right[:K])
        else:
            rtail=[Blank()]; ri=items(c.right[:-1])
    if kind=='blank':
        m=match_unit_tail(li,True)
        if not m: return False
        rest,A,b=m; k=A
        if not rest and lhead!=[Blank()]: return _full_jump(sim)
        if k<1: return False
        newtail=[('11',k),'001',('10',A-k),'00',('10',b+3*k),'1']
        cost=k*(4*A+8*b+30)+10*k*(k-1)
        sim.visits+=2*k
    elif kind=='gap':
        m=match_unit_tail(li,False)
        if not m: return False
        rest,A,b=m
        if not rest and lhead!=[Blank()]: return _full_jump(sim)
        rr=Rd(ri,1); rr.lit('11'); z=0
        # count zeros
        while True:
            n=rr.runs('00')
            if n: z+=2*n; continue
            if rr.peek()=='0': rr.adv(); z+=1; continue
            break
        if rtail!=[Blank()] and not rd_rest_right(Rd_copy(rr)): return _full_jump(sim)
        k=min(A, z//6 - 1)
        if LOG is not None: LOG('gap', sim.steps, A, b, z, k)
        if k<1: return False
        newtail=[('11',k),'001',('10',A-k),'00',('10',b+3*k)]
        # remove 6k zeros right after the leading 11
        ri2=['11',('00',(z-6*k)//2)] + (['0'] if (z-6*k)%2 else []) + rd_rest_right(rr)
        cost=k*(4*A+8*b+30)+10*k*(k-1)
        c.right=totoks(ri2)+rtail
    else:
        m=match_unit_tail(li,False)
        if not m: return False
        rest,A,b=m
        if not rest and lhead!=[Blank()]: return _full_jump(sim)
        if b<1: return False
        rr=Rd(ri,1); rr.lit('10'); n=0
        while True:
            x=rr.runs('11')
            if x: n+=2*x; continue
            if rr.peek()=='1': rr.adv(); n+=1; continue
            break
        if rtail!=[Blank()] and not rd_rest_right(Rd_copy(rr)): return _full_jump(sim)
        if n%2==0 or n<7: return False
        k=min(A,(n-7)//2)
        if LOG is not None: LOG('ones', sim.steps, A, b, n, k)
        if k<1: return False
        newtail=[('11',k),'001',('10',A-k),'00',('10',b+k)]
        ri2=['10',('11',(n-2*k)//2),'1']+rd_rest_right(rr)
        cost=k*(4*A+8*b+22)+2*k*(k-1)
        c.right=totoks(ri2)+rtail
    newtail=[x for x in newtail if x!='' and not (isinstance(x,tuple) and x[1]==0)]
    c.left=lhead+totoks(rest+newtail)
    sim.steps+=cost; sim.jumps+=1
    return True

def Rd_copy(r):
    import copy
    return copy.deepcopy(r)

def _full_jump(sim):
    norm(sim.c)
    c=sim.c
    # retry with the whole tape normalised (lhead becomes [Blank()])
    global _FORCE_FULL
    _FORCE_FULL=True
    try: return jump(sim)
    finally: _FORCE_FULL=False
_FORCE_FULL=False

def rd_rest_right(r):
    out=[]
    for idx in range(r.i, len(r.q)):
        k=r.q[idx]
        if k[0]=='s':
            s=k[1][r.off:] if idx==r.i else k[1]
            if s: out.append(s)
        else:
            n=k[2]
            if idx==r.i and r.off>0:
                part=k[1][r.off:]
                out.append(part)
                if n-1>0: out.append((k[1],n-1))
            elif n>0: out.append((k[1],n))
    return out

def run(sim, until_steps=None, until_visit=None, on_visit=None, use_jumps=True, maxmoves=10**9):
    chk=0
    while sim.moves<maxmoves:
        if until_steps is not None and sim.steps>=until_steps: return
        if until_visit is not None and sim.visits>=until_visit: return
        c=sim.c
        if use_jumps and (c.state in (0,4)):
            r=c.right
            if (c.state==4 and (r==[Blank()] or (len(r)>2 and r[0]==1 and r[1]==0))) or (c.state==0 and len(r)>2 and r[0]==1 and r[1]==1):
                if jump(sim):
                    continue
        ev=sim.move()
        if ev=='visit' and on_visit:
            norm(sim.c)
            on_visit(sim)


def epochs(maxsteps, out=print):
    """The countdowns that start at the blank right end: (visit, step, A) with the middle run (10)^A and an empty
    right run at their first round."""
    s = Sim(); res = []
    orig = match_unit_tail
    def spy(li, t1):
        m = orig(li, t1)
        if m and t1 and m[2] == 0:
            res.append((s.visits, s.steps, m[1]))
            out("visit %d  step %d  A = %d%s" % (s.visits, s.steps, m[1],
                ("   3A+2 of the last = %d" % (3 * res[-2][2] + 2)) if len(res) > 1 else ""))
        return m
    globals()['match_unit_tail'] = spy
    try:
        run(s, until_steps=maxsteps)
    finally:
        globals()['match_unit_tail'] = orig
    return res


def flat(items):
    return ''.join(x if isinstance(x, str) else x[0] * x[1] for x in items)


def check(maxsteps):
    import subprocess
    tmrun = os.environ.get("TMRUN", "./tmrun")
    p = subprocess.run([tmrun, "1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB", str(maxsteps), "at", "E", "R", str(10**8)],
                       capture_output=True, text=True)
    D = {}
    for l in p.stdout.splitlines():
        w = l.split()
        if w[0] in ('running', 'halted'):
            continue
        cells = []
        for t in w[1:]:
            m = re.fullmatch(r'([01])(?:\^(\d+))?', t)
            if m:
                cells.append(m.group(1) * int(m.group(2) or 1))
            else:
                m = re.fullmatch(r'([A-F])>([01])', t)
                cells.append(m.group(2))
        D[int(w[0])] = ''.join(cells).strip('0')
    s = Sim(); n = [0, 0]
    def ov(sim):
        li, ri = norm(sim.c)
        if sim.steps in D:
            n[0] += 1
            if flat(li).strip('0') != D[sim.steps]:
                n[1] += 1
                print("MISMATCH at step", sim.steps)
        else:
            n[1] += 1
            print("no direct visit at step", sim.steps)
    run(s, until_steps=maxsteps, on_visit=ov)
    print("direct visits: %d; accelerated run stopped at %d of them (%d jumps); mismatches: %d" % (len(D), n[0], s.jumps, n[1]))
    return n[1] == 0


if __name__ == '__main__':
    cmd, n = sys.argv[1], int(float(sys.argv[2]))
    if cmd == 'epochs':
        epochs(n)
    elif cmd == 'check':
        sys.exit(0 if check(n) else 1)
    elif cmd == 'ones':
        s = Sim()
        run(s, until_steps=n)
        while True:
            if s.move() == 'visit':
                break
        li, ri = norm(s.c)
        print(s.steps, flat(li).count('1') + flat(ri).count('1'))
