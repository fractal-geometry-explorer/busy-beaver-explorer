"""ladder32.py: the run of 1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA--- as a map on (rung, length of one block).

The table is shared (renaming, mirror) with 1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA (this table started in state D)
and 1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB--- (started in state B, mirrored).

Stage: the head, in state E, is on a blank cell right after a 1, with only blanks to its right.  The tape is read
leftwards from the head as gaps (numbers of 0s) between consecutive 1s; T^c is a run of c gaps 2.  A stage is written
P T^M S: P the prefix (next to the head), T^M the main block, S a short tail (empty or 1).  The prefixes of the run
are the *rungs* of one fixed ladder  Q_0 = (empty), Q_1 = 1 0, Q_2 = 2 1, Q_3 = 1 0 2 2 1 0, Q_4 = T^5 1, ...

    branch rung:   M even -> an earlier rung, M' = (3M + a)/2;     M odd -> the next rung, M' = (3M + b)/2
    forced rung:   the next rung, M' = M + c

    python3 ladder32.py rungs [N]         the first N rungs with their constants (default 30)
    python3 ladder32.py climb DIGITS [S]  climb until a block has about DIGITS digits (or for S seconds)
    python3 ladder32.py map [N]           test the map on rungs 0..N-1, M mod 12, tails empty and 1, M of 600 digits
    python3 ladder32.py small [N]         rungs 0..N-1 (default 16), every small M: where the map fails, and halts
    python3 ladder32.py edge [SECONDS]    random rungs 6..199 with M from 1/100 to 5 times the longest block of the rung:
                                          halts, and the largest M / block for which the map fails
    python3 ladder32.py orbit S DIGITS    the run from blank tape started in state S (A, B, D) until M has DIGITS digits,
                                          compared with the map at every stage
    python3 ladder32.py merge [N]         compares the first N stages (default 2000) of the three starts
    python3 ladder32.py reload [N]        sampler test: N events of the run, each reloaded from its code and continued

The simulator is tools/py/bbtools/rleaccel.py (3-cell blocks; every jump is proved before use).  Trusted computation;
the map is fitted and tested, not proved.
"""
import collections, os, random, sys, time

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..')
sys.path.insert(0, os.path.join(ROOT, 'tools', 'py', 'bbtools'))
import rleaccel as R

sys.set_int_max_str_digits(0)
MACHINE = '1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---'


class Run:
    """events: head on the blank right side about to turn, state q in {B,E}; word read leftwards from the head:
    z zeros, 1, then gaps; coded as (q, z, tokens) with tokens ints (gaps) and ('T',c) for c gaps equal 2 (c>=3)"""
    def __init__(s, start=None, state='A'):
        s.s = R.Sim(MACHINE, 3); s.s.q = 'ABCDEF'.index(state)
        s.loaded = start is not None
        if start: s.load(*start)
    def load(s,q,z,toks):
        # build word from near to far, then cut in 3-blocks aligned at the head
        sm=s.s; seq=[]  # list of (string,count)
        seq.append(('0'*z+'1',1))
        for t in toks:
            if isinstance(t,tuple): seq.append(('001',t[1]))
            else: seq.append(('0'*t+'1',1))
        # near->far string with repeats; re-block to 3 cells (near->far), stored value is left->right
        blocks=[]; buf=''
        def flush():
            nonlocal buf
            while len(buf)>=3: blocks.append((buf[:3],1)); buf=buf[3:]
        for w,c in seq:
            if c==1 or len(w)!=3: buf+=w*c; flush()
            else:
                r=len(buf); rot=(buf+w*2)  # first block then periodic
                if c>2:
                    # buf + (001)^c = first + X^(c-1) + rest
                    full=buf+w*3; first=full[:3]; X=full[3:6]
                    blocks.append((first,1)); 
                    if buf=='' : X=w
                    blocks.append((X,c-1)); buf=(buf+w)[ -r:] if r else ''
                    # remaining letters = last r letters of w
                else: buf+=w*c; flush()
        while len(buf)%3: buf+='0'
        flush()
        st=[[0,R.INF]]
        for b,c in reversed(blocks):
            v=int(b[::-1],2)
            if st[-1][0]==v:
                if st[-1][1]!=R.INF: st[-1][1]+=c
            else: st.append([v,c])
        sm.L=st; sm.R=[[0,R.INF]]; sm.q='ABCDEF'.index(q); sm.d=1
    def read(s,q,near):
        """near: string of cells directly left of the head (near first) inside the current block"""
        sm=s.s; out=[]; gap=0; first=None
        def one():
            nonlocal gap,first
            if first is None: first=gap
            else: out.append(gap)
            gap=0
        def feed(w):
            nonlocal gap
            for ch in w:
                if ch=='1': one()
                else: gap+=1
        feed(near)
        for v,c in reversed(sm.L[1:]):
            w=format(v,'03b')[::-1]
            if c>6:
                assert w.count('1')==1,(w,c)
                feed(w*2); out.append(('T',c-3)); feed(w)
            else: feed(w*c)
        t=[]
        for g in out:
            if g==2: g=('T',1)
            if isinstance(g,tuple) and t and isinstance(t[-1],tuple): t[-1]=('T',t[-1][1]+g[1])
            else: t.append(g)
        t2=[]
        for g in t:
            if isinstance(g,tuple) and g[1]<3: t2+=[2]*g[1]
            else: t2.append(g)
        return (q,first or 0,tuple(t2))
    def next(s,cap=10**6):
        sm=s.s; n0=sm.nmacro
        if not hasattr(s,'q'): s.q=[]; s.first=getattr(s,'loaded',False)
        while not s.q:
            if sm.d==1 and (len(sm.R)==1 or (len(sm.R)==2 and sm.R[-1][1]==1)):
                cells=[0,0,0] if len(sm.R)==1 else [int(x) for x in format(sm.R[-1][0],'03b')]
                p=0; q=sm.q
                for _ in range(200):
                    if p<0 or p>2: break
                    if cells[p]==0 and not any(cells[p:]) and 'ABCDEF'[q] in 'BE' :
                        if s.first: s.first=False
                        else: s.q.append(s.read('ABCDEF'[q],''.join(map(str,cells[:p][::-1]))))
                    t=sm.mm.T[(q,cells[p])]
                    if t is None: break
                    cells[p]=t[0]; p+=t[1]; q=t[2]
            sm.run(sm.nmacro+1)
            if sm.halted: s.q.append(('HALT',))
            elif sm.nmacro-n0>cap: s.q.append(('CAP',))
        return s.q.pop(0)

def txt(P):
    def f(g):
        if not isinstance(g, tuple):
            return str(g)
        return 'T^%d' % g[1] if g[1] < 10 ** 15 else 'T^(~10^%d)' % (len(str(g[1])) - 1)
    return ' '.join(f(g) for g in P) or '(empty)'


def split(e):
    """event (E, z, tokens) -> (z, prefix, M, tail) at its longest block"""
    ts = e[2]; big = -1; at = None
    for i, t in enumerate(ts):
        if isinstance(t, tuple) and t[1] > big:
            big = t[1]; at = i
    return None if at is None else (e[1], ts[:at], big, ts[at + 1:])


def next_stage(P, M, S, cap=10 ** 6):
    toks = list(P) + ([('T', M)] if M >= 3 else [2] * M) + list(S)
    r = Run(('E', 0, tuple(toks)))
    while True:
        e = r.next(cap)
        if len(e) == 1:
            return e[0]
        if e[0] == 'E':
            return e


class Ladder:
    def __init__(self, digits=300):
        self.B = 12 * 10 ** digits; self.Q = [()]; self.rule = []; self.idx = {(): 0}

    def one(self, P, M):
        e = next_stage(P, M, ())
        if isinstance(e, str):
            return e
        z, N, M2, S = split(e)
        if z or M2 * 1000 < self.B or any(isinstance(t, tuple) and t[1] * 1000 > self.B for t in N):
            return 'too large for the main block used'
        return N, M2

    def grow(self):
        P = self.Q[-1]; B = self.B
        o = self.one(P, B + 1); v = self.one(P, B)
        for x in (o, v):
            if isinstance(x, str):
                return x
        if o[0] == v[0]:
            self.rule.append(('forced', o[1] - B - 1))
            if v[1] - B != o[1] - B - 1:
                return 'not of the expected form'
        else:
            if v[0] not in self.idx:
                return 'drops to a prefix that is not a rung'
            self.rule.append(('branch', self.idx[v[0]], 2 * v[1] - 3 * B, 2 * o[1] - 3 * (B + 1)))
        if o[0] in self.idx:
            return 'the ladder closes'
        self.idx[o[0]] = len(self.Q); self.Q.append(o[0])
        return 'ok'

    def need(self, i):
        while len(self.rule) <= i:
            a = self.grow()
            if a != 'ok':
                raise RuntimeError('rung %d: %s' % (len(self.rule), a))

    def map(self, i, M):
        self.need(i); r = self.rule[i]
        if r[0] == 'forced':
            return i + 1, M + r[1]
        return (r[1], (3 * M + r[2]) // 2) if M % 2 == 0 else (i + 1, (3 * M + r[3]) // 2)


def rungs(n):
    L = Ladder(); L.need(n)
    for i in range(n):
        r = L.rule[i]
        print('Q_%d = %s   %s' % (i, txt(L.Q[i]), 'forced, c = %d' % r[1] if r[0] == 'forced' else
                                  'even: Q_%d, a = %d; odd: b = %d' % r[1:]))


def climb(digits, secs=1e9):
    L = Ladder(digits); t = time.time(); a = 'ok'
    while a == 'ok' and time.time() - t < secs:
        a = L.grow()
    big = max(x[1] for x in L.Q[-1] if isinstance(x, tuple))
    br = [r for r in L.rule if r[0] == 'branch']
    print('stopped:', a, '; rungs', len(L.rule), 'of which branch', len(br), '; digits of the last block', len(str(big)),
          '; seconds', round(time.time() - t))
    print('drops go to rungs', dict(sorted(collections.Counter(r[1] for r in br).items())))


def test_map(n):
    L = Ladder(620); L.need(n); bad = tests = 0; B = 12 * 10 ** 600
    for i in range(n):
        for S in ((), (1,)):
            for r in range(12):
                e = next_stage(L.Q[i], B + r, S); tests += 1
                j, M = L.map(i, B + r)
                if isinstance(e, str) or split(e)[:3] != (0, L.Q[j], M) or split(e)[3] not in ((), (1,)):
                    bad += 1
    print('rungs', n, 'tests', tests, 'exceptions', bad)
    return bad


def small(n):
    L = Ladder(); L.need(n)
    for i in range(n):
        size = sum(t[1] if isinstance(t, tuple) else 1 for t in L.Q[i]); last = [-1, -1]; halts = []; tot = 0; un = 0
        for M in range(3, max(40, 4 * size)):
            for S in ((), (1,)):
                e = next_stage(L.Q[i], M, S, 10 ** 5); tot += 1; j, M2 = L.map(i, M)
                if e == 'HALT':
                    halts.append((M, S))
                if e == 'CAP':
                    un += 1
                want = list(L.Q[j]) + ([('T', M2)] if M2 >= 3 else [2] * max(M2, 0))
                if isinstance(e, str) or M2 < 0 or e[1] != 0 or list(e[2]) not in (want, want + [1]):
                    last[M % 2] = M
        print('Q_%d = %s: tapes %d, largest M where the map fails: even %d, odd %d; not finished %d; halting %s' % (
            i, txt(L.Q[i]), tot, last[0], last[1], un, halts), flush=True)


def edge(secs, seed=1):
    L = Ladder(); L.need(200); random.seed(seed); t = time.time(); n = 0; bad = collections.Counter(); worst = {}
    while time.time() - t < secs:
        i = random.randrange(6, 200); q = L.Q[i]; b = max(x[1] for x in q if isinstance(x, tuple))
        M = int(b * 10 ** random.uniform(-2, 0.7)) + 3
        e = next_stage(q, M, random.choice(((), (1,))), 10 ** 5); n += 1
        if isinstance(e, str):
            bad[e] += 1
        j, M2 = L.map(i, M); want = list(L.Q[j]) + [('T', M2)]
        if isinstance(e, str) or M2 < 3 or e[1] or list(e[2]) not in (want, want + [1]):
            k = (L.rule[i][0], 'odd' if M % 2 else 'even'); worst[k] = max(worst.get(k, 0), round(M / b, 3))
    print('tapes', n, '; halts', bad['HALT'], '; not finished', bad['CAP'], '; largest M / block where the map fails', worst)


def orbit(state, digits, secs=1e9):
    L = Ladder(400); r = Run(state=state); lim = 10 ** digits; t = time.time()
    n = used = bad = deep = 0; prev = None; first = None; low = None; use = collections.Counter(); M = 0
    while M < lim and time.time() - t < secs:
        e = r.next(10 ** 7)
        if len(e) == 1:
            print('stopped:', e[0], 'after', n, 'stages'); return
        if e[0] != 'E':
            continue
        n += 1; q = split(e)
        if q is None:
            prev = None; continue
        z, P, M, S = q
        if prev is not None:
            used += 1; bad += (z, P, M) != prev
        prev = None
        if P not in L.idx and len(L.Q) < 300:
            L.need(300)
        i = L.idx.get(P)
        if i is not None and z == 0:
            size = sum(x[1] if isinstance(x, tuple) else 1 for x in P)
            use[i] += 1
            if M > 2 * size + 20:
                j, M2 = L.map(i, M); prev = (0, L.Q[j], M2)
                first = first or (n, i, M)
            if i > deep:
                deep = i; low = (n, len(str(M)))
    print('start %s: stages %d, first compared stage: number %d, rung %d, M = %d' % ((state, n) + first))
    print('  stages compared with the map %d, differences %d; main block %d digits; highest rung %d (stage %d, main block %d digits)'
          '; seconds %d' % (used, bad, len(str(M)), deep, low[0], low[1], time.time() - t))


def stages(state, n):
    r = Run(state=state); out = []
    while len(out) < n:
        e = r.next(10 ** 7)
        if len(e) == 1:
            break
        if e[0] == 'E' and split(e):
            out.append(split(e))
    return out


def merge(n):
    O = {s: stages(s, n) for s in 'ABD'}
    for a, b in ('AB', 'AD', 'BD'):
        pos = {x[:3]: (k, x[3]) for k, x in enumerate(O[b])}
        h = [(k, x) + pos[x[:3]] for k, x in enumerate(O[a]) if x[:3] in pos]
        print('starts', a, b, ': stages with the same prefix and main block', len(h), 'of', n, '; same tail', sum(q[1][3] == q[3] for q in h),
              '; first', [(q[0] + 1, q[2] + 1, txt(q[1][1]), q[1][2]) for q in h[:2]])


def reload(n):
    r = Run(); prev = None; bad = 0
    for _ in range(n):
        e = r.next()
        if prev is not None:
            bad += Run(prev).next() != e
        prev = e if len(e) == 3 and e[2] else None
    print('events', n, 'differences after reloading', bad)
    return bad


if __name__ == '__main__':
    a = sys.argv[1:]; cmd = a[0] if a else 'rungs'
    arg = lambda k, d: type(d)(a[k]) if len(a) > k else d
    if cmd == 'rungs':
        rungs(arg(1, 30))
    elif cmd == 'climb':
        climb(int(a[1]), arg(2, 1e9))
    elif cmd == 'map':
        sys.exit(1 if test_map(arg(1, 100)) else 0)
    elif cmd == 'small':
        small(arg(1, 16))
    elif cmd == 'edge':
        edge(arg(1, 60))
    elif cmd == 'orbit':
        orbit(a[1], int(a[2]), arg(3, 1e9))
    elif cmd == 'merge':
        merge(arg(1, 2000))
    elif cmd == 'reload':
        sys.exit(1 if reload(arg(1, 400)) else 0)
