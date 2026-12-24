"""ladder.py: the run of 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB--- as a map on (rung, length of one block).

The table is shared (renaming, mirror) with 1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB--- (this table started in state C)
and 1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD--- (started in state D).

Event: the head is in state C on the first cell right of all 1s.  The tape is then a list of blocks of 1s separated by
single 0s, written n1,...,nk.  A *stage* is an event with last block 0 or 3; the list is then  P, M, e  with e in {0, 3},
M the main block and P the prefix.  The prefixes of the run are the *rungs* P_0 = (), P_1 = (1), P_2 = (1,39),
P_3 = (73), ... of one fixed ladder, and from stage to stage

    M = 0 mod 3:   P_i -> P_i without its last block L,   M -> 4M/3 + L + 5        (L = 0 for i = 0)
    M = 1 mod 3:   P_i -> P_(i+1),                        M -> (4M - 1)/3 + C_i
    M = 2 mod 3:   P_i -> P_(i+1),                        M -> (4M - 5)/3 + C_i

    python3 ladder.py check             the list simulator against a plain cell-by-cell simulator (random lists)
    python3 ladder.py rungs [N]         print the first N rungs and constants C_i (default 25)
    python3 ladder.py climb DIGITS      climb until a block has about DIGITS digits; reports a halt if one occurs
    python3 ladder.py map [N]           test the map on rungs 0..N-1, every remainder of M mod 18, M of 2,500 digits
    python3 ladder.py small [N]         rungs 0..N-1 (default 8): every M below 6 (|P_i| + 1); where the map fails, halts
    python3 ladder.py orbit S DIGITS    the run from blank tape started in state S (A, C, D) until M has DIGITS digits,
                                        by the list simulator, compared at every stage with the map
    python3 ladder.py merge [N]         compares the first N stages (default 3000) of the three starts A, C, D with each other

Exact integer simulation (trusted computation).  The map itself is fitted: it is tested, not proved.
"""
import collections, random, sys, time

sys.set_int_max_str_digits(0)
MACHINE = '1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---'


class Lists:
    """The tape as block lengths: n = lengths of the blocks of 1s left of the head, separated by single 0s (n[0] borders the
    blank side; a 0 is an extra 0 cell); r = the cells right of the head, nearest last, as '0', '1' or a number m > 0 for
    (010)^m; s = state; d = 1 if the head is about to read the nearest right cell, 0 for the nearest left cell."""
    __slots__=('n','r','s','d','ops')
    def __init__(z,n): z.n=list(n); z.r=[]; z.s='C'; z.d=1; z.ops=0
    def step(z):
        n=z.n; r=z.r; s=z.s; z.ops+=1
        if z.d:
            if s=='B' and r and type(r[-1]) is not str:
                n[-1]+=3*r.pop(); return 1
            if s=='C' and not r and len(n)>1:
                b=n[-1]
                if b>=7 and b%3==1:
                    j=(b-1)//6; n[-2]+=8*j; n[-1]-=6*j; return 1
            if not r: b=0
            else:
                v=r.pop()
                if type(v) is str: b=v=='1'
                else:
                    if v>1: r.append(v-1)
                    r+=['0','1']; b=0
            if s=='A': n[-1]+=1; z.s='F' if b else 'B'
            elif s=='B':
                if b: z.pr('0'); z.s='D'; z.d=0
                else: n[-1]+=1; z.s='C'
            elif s=='C':
                if b: n[-1]+=1; z.s='A'
                else: r.append('1'); z.s='B'; z.d=0
            elif s=='D':
                if b: r.append('1'); z.s='E'; z.d=0
                else: n[-1]+=1; z.s='E'
            elif s=='E':
                if b: z.pr('0'); z.s='B'; z.d=0
                else: z.pl0(); z.s='C'
            else:
                if b: return 0
                z.pl0(); z.s='B'
        else:
            if s=='B' and n[-1]>=10 and len(r)>=4 and r[-1]=='1' and r[-2]=='1' and r[-3]=='0' and type(r[-4]) is not str and n[-1]%3==1 and len(n)>1:
                j=min((n[-1]-1)//9, r[-4]-1)
                if j>0:
                    n[-2]+=12*j; n[-1]-=9*j; r[-4]-=j; return 1
            if s=='B' and n[-1]>=3:
                q,n[-1]=divmod(n[-1],3)
                if r and type(r[-1]) is not str: r[-1]+=q
                else: r.append(q)
                return 1
            if n[-1]>0: n[-1]-=1; b=1
            else:
                b=0
                if len(n)>1: n.pop()
            if s=='B':
                if b: z.pr('0'); z.s='D'
                else: n[-1]+=1; z.s='C'; z.d=1
            elif s=='D':
                if b: r.append('1'); z.s='E'
                else: n[-1]+=1; z.s='E'; z.d=1
            else:
                if b: z.pr('0'); z.s='B'
                else: z.pl0(); z.s='C'; z.d=1
        return 1
    def pr(z,c):
        if z.r: z.r.append(c)
    def pl0(z):
        if len(z.n)==1 and z.n[0]==0: return
        z.n.append(0)
    def event(z):
        return z.s == 'C' and z.d == 1 and not z.r

    def stage(z, cap=10 ** 8):
        """Run to the next stage: 'ok', 'HALT' or 'CAP' (more than cap operations)."""
        first = True; stop = z.ops + cap
        while True:
            if not first and z.event() and len(z.n) >= 2 and z.n[-1] in (0, 3):
                return 'ok'
            first = False
            if not z.step():
                return 'HALT'
            if z.ops > stop:
                return 'CAP'


def next_stage(P, M, e, cap=10 ** 8):
    z = Lists(list(P) + [M, e])
    a = z.stage(cap)
    return (tuple(z.n[:-2]), z.n[-2], z.n[-1]) if a == 'ok' else a


class Ladder:
    """Rungs and constants, computed on demand with a main block of `digits` digits, 1 mod 3."""
    def __init__(self, digits=300):
        self.B = 3 * 10 ** digits + 1; self.P = [()]; self.C = []; self.ops = 0

    def grow(self):
        z = Lists(list(self.P[-1]) + [self.B, 0]); a = z.stage(); self.ops += z.ops
        if a != 'ok':
            return a
        Q, M = tuple(z.n[:-2]), z.n[-2]
        if any(x * 1000 > self.B for x in Q) or M * 1000 < self.B:
            return 'too large for the main block used'
        self.P.append(Q); self.C.append(M - (4 * self.B - 1) // 3)
        return 'ok'

    def need(self, i):
        while len(self.C) <= i:
            a = self.grow()
            if a != 'ok':
                raise RuntimeError('rung %d: %s' % (len(self.C), a))

    def map(self, i, M):
        """(prefix, main block) one stage after (P_i, M)"""
        if M % 3 == 0:
            return self.P[i][:-1], 4 * M // 3 + (self.P[i][-1] if i else 0) + 5
        self.need(i)
        return self.P[i + 1], (4 * M - (1 if M % 3 == 1 else 5)) // 3 + self.C[i]


def plain(lst, cap=10 ** 8):
    """Cell-by-cell run from the event with this list to the next event; the list there, or 'HALT'."""
    T = [[None if MACHINE[7 * i + 3 * b + 2] == '-' else (int(MACHINE[7 * i + 3 * b]), 1 if MACHINE[7 * i + 3 * b + 1] == 'R' else -1,
          ord(MACHINE[7 * i + 3 * b + 2]) - 65) for b in (0, 1)] for i in range(6)]
    w = [int(c) for c in '0'.join('1' * x for x in lst)]
    pad = 50; t = [0] * pad + w + [0] * (len(w) + 200); p = pad + len(w); s = 2; hi = p - 1
    for _ in range(cap):
        q = T[s][t[p]]
        if q is None:
            return 'HALT'
        t[p] = q[0]
        if q[0] and p > hi:
            hi = p
        p += q[1]; s = q[2]
        while hi > 0 and not t[hi]:
            hi -= 1
        if s == 2 and t[p] == 0 and hi < p:
            a = t.index(1)
            return [len(x) for x in ''.join(map(str, t[a:p])).split('0')]
    return 'CAP'


def strip(l):
    l = list(l)
    while len(l) > 1 and l[0] == 0:
        l = l[1:]
    return l


def check():
    random.seed(4); bad = n = halts = 0
    for _ in range(1500):
        l = [random.randint(1, 40) for _ in range(random.randint(1, 5))]
        for _ in range(12):
            z = Lists(l); a = None; first = True
            while a is None:
                if not first and z.event():
                    a = strip(z.n); break
                first = False
                if z.n[-1] >= 7 and z.n[-1] % 3 == 1 and z.event():      # chained bounces: compare the end of the chain
                    j = (z.n[-1] - 1) // 6; w = l
                    for _ in range(j if len(z.n) > 1 else 0):
                        w = plain(w)
                    if len(z.n) > 1:
                        z.step(); a = strip(z.n); b = w; break
                if not z.step():
                    a = 'HALT'
                b = None
            if b is None:
                b = plain(l)
            n += 1; bad += a != b; halts += a == 'HALT'
            if a == 'HALT' or a != b or sum(a) > 400:
                break
            l = a
    print('events compared', n, 'differences', bad, 'halts', halts)
    return bad


def short(P):
    return '(' + ', '.join(str(x) if x < 10 ** 15 else '~10^%d' % (len(str(x)) - 1) for x in P) + ')'


def rungs(n):
    L = Ladder(); L.need(n)
    for i in range(n):
        print('P_%d = %s   C_%d = %s' % (i, short(L.P[i]), i, L.C[i]))


def climb(digits):
    L = Ladder(digits); t = time.time(); a = 'ok'
    while a == 'ok':
        a = L.grow()
    heads = collections.Counter(P[:-1] for P in L.P[1:])
    idx = {P: i for i, P in enumerate(L.P[:200])}
    print('stopped:', a, '; rungs', len(L.P) - 1, '; digits of the last block', len(str(L.P[-1][-1])), '; operations', L.ops,
          '; seconds', round(time.time() - t))
    print('head of a rung (the rung without its last block), by rung number:',
          {idx.get(h, short(h)): c for h, c in heads.most_common(12)}, 'heads that are not rungs:', sum(h not in idx for h in heads))


def test_map(n):
    L = Ladder(2600); B = 18 * 10 ** 2500; bad = tests = 0
    for i in range(n):
        L.need(i)
        for e in (0, 3):
            for r in range(18):
                q = next_stage(L.P[i], B + r, e); tests += 1
                if isinstance(q, str) or q[:2] != L.map(i, B + r):
                    bad += 1
    print('rungs', n, 'tests', tests, 'exceptions', bad)
    return bad


def small(n):
    L = Ladder(); L.need(n)
    for i in range(n):
        size = sum(L.P[i]) + len(L.P[i]); last = {}; halts = []; tot = 0
        for M in range(1, max(60, 6 * (size + 1))):
            for e in (0, 3):
                q = next_stage(L.P[i], M, e, 10 ** 7); tot += 1
                if q == 'HALT':
                    halts.append((M, e))
                if isinstance(q, str) or q[:2] != L.map(i, M):
                    last[M % 3] = M
        print('P_%d = %s: tapes %d, largest M (by M mod 3) where the map fails %s, -3 C/4 = %g, halting (M, e): %s' % (
            i, short(L.P[i]), tot, dict(sorted(last.items())), -0.75 * L.C[i], halts), flush=True)


def orbit(state, digits):
    L = Ladder(400); idx = {(): 0}; z = Lists([0]); z.s = state; lim = 10 ** digits
    n = bad = used = 0; deep = 0; low = None; t = time.time(); prev = None; first = None; use = collections.Counter()
    while True:
        a = z.stage()
        if a != 'ok':
            print('stopped:', a, 'after', n, 'stages'); return
        n += 1; P, M = tuple(z.n[:-2]), z.n[-2]
        if prev is not None:
            used += 1; bad += (P, M) != prev
        i = idx.get(P)
        if i is None and len(L.P) < 200:
            while len(L.P) < 200:
                L.need(len(L.C)); idx[L.P[-1]] = len(L.P) - 1
            i = idx.get(P)
        prev = None
        if i is not None and 4 * M + 3 * min(0, L.C[i] if i < len(L.C) else 0) > 30:
            prev = L.map(i, M)
            if first is None:
                first = (n, i, M)
            use[i] += 1
            if i > deep:
                deep = i; low = (n, len(str(M)))
        if M > lim:
            break
    print('start %s: stages %d, first stage on the ladder: number %d, rung %d, M = %d' % ((state, n) + first))
    print('  stages compared with the map %d, differences %d; main block %d digits; highest rung %d (stage %d, main block %d digits)'
          '; seconds %d' % (used, bad, len(str(M)), deep, low[0], low[1], time.time() - t))
    print('  stages per rung', [use[i] for i in range(deep + 1)])


def merge(n):
    O = {}
    for s in 'ACD':
        z = Lists([0]); z.s = s; O[s] = []
        for _ in range(n):
            if z.stage() != 'ok':
                break
            O[s].append(((tuple(z.n[:-2]), z.n[-2]), z.n[-1]))
    for a, b in ('AC', 'AD', 'CD'):
        pos = {x: (k, e) for k, (x, e) in enumerate(O[b])}
        h = [(k, x, e) + pos[x] for k, (x, e) in enumerate(O[a]) if x in pos]
        print('starts', a, b, ': stages with the same prefix and main block', len(h), 'of', n, '; same last block', sum(q[2] == q[4] for q in h))
        if len(h) > n // 2:
            k, (P, M), e, k2, e2 = h[0]
            print('   from stage %d of %s (last block %d) = stage %d of %s (last block %d): prefix %s, main block %d; without a gap after that: %s' % (
                k + 1, a, e, k2 + 1, b, e2, short(P), M, len(h) == n - max(k, k2)))


if __name__ == '__main__':
    a = sys.argv[1:]; cmd = a[0] if a else 'rungs'
    if cmd == 'check':
        sys.exit(1 if check() else 0)
    elif cmd == 'rungs':
        rungs(int(a[1]) if len(a) > 1 else 25)
    elif cmd == 'climb':
        climb(int(a[1]))
    elif cmd == 'map':
        sys.exit(1 if test_map(int(a[1]) if len(a) > 1 else 200) else 0)
    elif cmd == 'small':
        small(int(a[1]) if len(a) > 1 else 8)
    elif cmd == 'merge':
        merge(int(a[1]) if len(a) > 1 else 3000)
    elif cmd == 'orbit':
        orbit(a[1], int(a[2]))
