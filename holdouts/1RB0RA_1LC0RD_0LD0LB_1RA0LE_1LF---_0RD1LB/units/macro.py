"""Exact simulation cluster by cluster.  usage: python3 macro.py STEPS [TH]
The tape is kept cell by cell; clusters are the intervals that hold all walls (equal neighbours).  Between
clusters the head travels and complements the background in one operation; each meeting with a cluster is run
once on a small window and remembered.  Prints the number of distinct meetings (the table) as the run goes."""
import sys, bisect, hashlib, pickle
M = "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB"
T = {}
for i, g in enumerate(M.split('_')):
    for r in range(2):
        t = g[3 * r:3 * r + 3]
        T[(i, r)] = None if t[2] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
A, B, C, D, E_, F = range(6)
RPH = [(A, 1), (A, 0), (B, 1), (D, 0)]; RSET = {p: i for i, p in enumerate(RPH)}; LSET = {(C, 1), (B, 0)}
CTX = 64; DEX = 2
FLIP = bytes([1, 0]) + bytes(range(2, 256))
class Halt(Exception): pass
class TooFar(Exception): pass

def local(key, TH):
    """key = (cells bytes, head offset, state, lblank, rblank).  Context: blank, or background continuing the end cells.
    Returns (vlo, new cells from vlo, exit offset, exit state, steps, intervals) with offsets relative to the key."""
    cells, hp, s, lb, rb = key
    n = len(cells); tape = [0] * CTX + list(cells) + [0] * CTX
    if not lb:
        for x in range(CTX - 1, -1, -1): tape[x] = 1 - tape[x + 1]
    if not rb:
        for x in range(CTX + n, len(tape)): tape[x] = 1 - tape[x - 1]
    p = CTX + hp; vlo = vhi = p; steps = 0; N = len(tape)
    def walls_view(side):
        v = tape[:]
        if side == 'R':
            for x in range(p, N): v[x] ^= 1
        else:
            for x in range(0, p + 1): v[x] ^= 1
        a = 0; b = N - 1
        if lb:
            while a < N and v[a] == 0: a += 1
        if rb:
            while b >= 0 and v[b] == 0: b -= 1
        w = [x for x in range(a, b) if v[x] == v[x + 1]]
        return w, a, b
    while True:
        rd = tape[p]; ex = None
        if (s, rd) in RSET and not rb:
            w, a, b = walls_view('R')
            if (not w or p >= w[-1] + 1 + DEX) and (not lb or a <= b and p > a): ex = 'R'
        elif (s, rd) in LSET and not lb:
            w, a, b = walls_view('L')
            if (not w or p <= w[0] - DEX) and (not rb or a <= b and p < b): ex = 'L'
        if ex: break
        t = T[(s, rd)]
        if t is None: raise Halt()
        tape[p] = t[0]; p += t[1]; s = t[2]; steps += 1
        if p < 3 or p > N - 4: raise TooFar()
        vlo = min(vlo, p); vhi = max(vhi, p)
        if steps > 10**6: raise TooFar()
    # intervals: groups of walls (in the view), each from its first wall cell to its last wall cell + 1
    iv = []
    pts = list(w)
    if lb and a <= b: pts = [a] + pts            # the first 1 at a blank edge belongs to the edge cluster
    if rb and a <= b: pts = pts + [b - 1] if b - 1 >= a else pts + [b]
    pts = sorted(set(pts))
    for x in pts:
        lo_, hi_ = x, x + 1
        if lb and x == a and (not w or w[0] != a): lo_, hi_ = a, a
        if iv and lo_ - iv[-1][1] - 1 < TH: iv[-1][1] = max(iv[-1][1], hi_)
        else: iv.append([lo_, hi_])
    if rb and a <= b:
        iv[-1][1] = b
    if lb and a <= b: iv[0][0] = a
    return (vlo - CTX, bytes(tape[vlo:vhi + 1]), p - CTX, s, steps, tuple((x - CTX, y - CTX) for x, y in iv))

class Sim:
    def __init__(self, TH=10, size=1 << 23):
        self.TH = TH; self.tape = bytearray(size); self.o = size // 2
        self.memo = {}; self.uses = {}; self.steps = 0
        # blank tape: run the first steps directly until the tape has a 1 and the head travels
        self.iv = []       # list of [lo, hi] absolute, sorted
        self.p = self.o; self.s = A
        self.direct_start()
    def direct_start(self, S0=20000):
        t = self.tape; p = self.p; s = self.s; n = 0
        while True:
            rd = t[p]
            if n >= S0 and ((s, rd) in RSET or (s, rd) in LSET):
                side = 'R' if (s, rd) in RSET else 'L'
                lo = t.find(1); hi = t.rfind(1); v = bytearray(t[lo:hi + 1]); q = p - lo
                if side == 'R': v[q:] = v[q:].translate(FLIP)
                else: v[:q + 1] = v[:q + 1].translate(FLIP)
                a = v.find(1); b = v.rfind(1)
                w = [x for x in range(a, b) if v[x] == v[x + 1]]
                iv = [[a, a]]
                for x in w + [b]:
                    lo_, hi_ = (x, x + 1) if x != b else (b, b)
                    if lo_ - iv[-1][1] - 1 < self.TH: iv[-1][1] = max(iv[-1][1], hi_)
                    else: iv.append([lo_, hi_])
                # need the head strictly inside a gap, at least 3 cells from both clusters
                k = bisect.bisect_left(iv, [q, -1])
                if 0 < k < len(iv) and q - iv[k - 1][1] > 3 and iv[k][0] - q > 3:
                    self.iv = [[x + lo, y + lo] for x, y in iv]; break
            tr = T[(s, rd)]; t[p] = tr[0]; p += tr[1]; s = tr[2]; n += 1
        self.p = p; self.s = s; self.steps = n
    def meet(self, i):
        """the head is at self.p next to (or inside) cluster i; run the meeting, merging neighbours when needed."""
        lo_i = i; hi_i = i
        while True:
            # merge neighbours closer than TH
            while lo_i > 0 and self.iv[lo_i][0] - self.iv[lo_i - 1][1] - 1 < self.TH: lo_i -= 1
            while hi_i < len(self.iv) - 1 and self.iv[hi_i + 1][0] - self.iv[hi_i][1] - 1 < self.TH: hi_i += 1
            lb = lo_i == 0; rb = hi_i == len(self.iv) - 1
            a = min(self.iv[lo_i][0], self.p) - 2; b = max(self.iv[hi_i][1], self.p) + 2
            key = (bytes(self.tape[a:b + 1]), self.p - a, self.s, lb, rb)
            r = self.memo.get(key)
            if r is None:
                r = local(key, self.TH); self.memo[key] = r
            vlo, cells, pex, s2, st, ivs = r
            # validity: everything the meeting touched, and its new clusters, must lie clear of the neighbours
            left_limit = self.iv[lo_i - 1][1] + 1 if not lb else None
            right_limit = self.iv[hi_i + 1][0] - 1 if not rb else None
            lo_touch = a + min([vlo, pex] + [x for x, y in ivs]); hi_touch = a + max([vlo + len(cells) - 1, pex] + [y for x, y in ivs])
            if left_limit is not None and lo_touch < left_limit + 1: lo_i -= 1; continue
            if right_limit is not None and hi_touch > right_limit - 1: hi_i += 1; continue
            break
        self.uses[key] = self.uses.get(key, 0) + 1
        self.tape[a + vlo:a + vlo + len(cells)] = cells
        self.p = a + pex; self.s = s2; self.steps += st
        self.iv[lo_i:hi_i + 1] = [[a + x, a + y] for x, y in ivs]
        return lo_i, len(ivs)
    def run(self, maxsteps, report=None):
        nrep = 0
        while self.steps < maxsteps:
            rd = self.tape[self.p]
            k = bisect.bisect_left(self.iv, [self.p, -1])      # first cluster with lo >= p
            if (self.s, rd) in RSET:
                if k < len(self.iv) and self.iv[k][0] > self.p or (k < len(self.iv) and self.iv[k][0] == self.p):
                    tgt = self.iv[k][0] - 1; d = tgt - self.p
                    if d > 0:
                        self.tape[self.p:tgt] = self.tape[self.p:tgt].translate(FLIP)
                        self.s, _ = RPH[(RSET[(self.s, rd)] + d) % 4]; self.p = tgt; self.steps += d
                    self.meet(k)
                else: raise RuntimeError("travelling right with no cluster ahead")
            else:
                assert (self.s, rd) in LSET, (self.s, rd)
                k -= 1
                while k >= 0 and self.iv[k][0] > self.p: k -= 1
                tgt = self.iv[k][1] + 1; d = self.p - tgt
                if d > 0:
                    self.tape[tgt + 1:self.p + 1] = self.tape[tgt + 1:self.p + 1].translate(FLIP)
                    if d % 2: self.s = C if self.s == B else B
                    self.p = tgt; self.steps += d
                self.meet(k)
            if report and self.steps >= nrep: report(self); nrep = self.steps + maxsteps / 20
    def digest(self):
        lo = self.tape.find(1); hi = self.tape.rfind(1)
        return hashlib.md5(bytes(self.tape[lo:hi + 1])).hexdigest(), self.p - lo, self.s, hi - lo + 1

if __name__ == "__main__":
    N = float(sys.argv[1]); TH = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    S = Sim(TH)
    def rep(S): print("steps %.3e  clusters %d  table entries %d" % (S.steps, len(S.iv), len(S.memo)), flush=True)
    try: S.run(N, rep)
    except Halt: print("HALT at about step", S.steps)
    print("final: steps %d, clusters %d, table entries %d, digest %s" % (S.steps, len(S.iv), len(S.memo), S.digest()))
    pickle.dump((S.memo, S.uses), open('memo_%g_%d.pkl' % (N, TH), 'wb'))
