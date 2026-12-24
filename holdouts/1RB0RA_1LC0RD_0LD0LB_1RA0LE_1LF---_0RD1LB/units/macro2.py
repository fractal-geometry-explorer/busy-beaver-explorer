"""Exact simulation cluster by cluster, with the background gaps kept only as lengths.
usage: python3 macro2.py STEPS [TH] [checkpoint.pkl]
State: clusters (cell strings holding every wall), gaps (lengths of the alternating stretches between them), and the
head about to meet one cluster.  Each distinct meeting (window of cells, head, state) is run once and remembered."""
import sys, pickle, hashlib, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from macro import T, A, B, C, D, RPH, RSET, LSET, CTX, DEX, Halt, TooFar, Sim
ALT = {0: bytes([0, 1] * 40000), 1: bytes([1, 0] * 40000)}
def alt(first, n):
    if n <= 80000: return ALT[first][:n]
    return (bytes([first, 1 - first]) * (n // 2 + 1))[:n]

def local2(key, TH):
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
        return [x for x in range(a, b) if v[x] == v[x + 1]], a, b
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
    pts = list(w)
    if lb and a <= b: pts = [a] + pts
    if rb and a <= b: pts = pts + [b]
    pts = sorted(set(pts)); iv = []
    for x in pts:
        lo_, hi_ = x, min(x + 1, b) if (rb and x == b) else x + 1
        if rb and x == b: lo_, hi_ = b, b
        if lb and x == a and (not w or w[0] != a): lo_, hi_ = a, a
        if iv and lo_ - iv[-1][1] - 1 < TH: iv[-1][1] = max(iv[-1][1], hi_)
        else: iv.append([lo_, hi_])
    if lb and iv:
        f1 = next((x for x in range(N) if tape[x]), None)
        if f1 is not None: iv[0][0] = min(iv[0][0], f1)
    if rb and iv:
        l1 = next((x for x in range(N - 1, -1, -1) if tape[x]), None)
        if l1 is not None: iv[-1][1] = max(iv[-1][1], l1)
    out = [(x - CTX, bytes(tape[x:y + 1])) for x, y in iv]
    return (vlo - CTX, vhi - CTX, p - CTX, s, ex, steps, tuple(out))

class Sim2:
    def __init__(self, TH=10):
        self.TH = TH; self.memo = {}; self.uses = {}
        S = Sim(TH)                      # start from the cell-level simulator's first configuration
        t = S.tape; self.steps = S.steps
        S.iv[0][0] = min(S.iv[0][0], t.find(1)); S.iv[-1][1] = max(S.iv[-1][1], t.rfind(1))
        self.cl = [bytes(t[a:b + 1]) for a, b in S.iv]
        self.gap = [S.iv[i + 1][0] - S.iv[i][1] - 1 for i in range(len(S.iv) - 1)]
        # move the head to the cluster it is travelling to
        import bisect
        rd = t[S.p]; k = bisect.bisect_left(S.iv, [S.p, -1])
        if (S.s, rd) in RSET:
            d = S.iv[k][0] - 1 - S.p; self.s = RPH[(RSET[(S.s, rd)] + d) % 4][0]; self.k = k; self.side = 'L'
        else:
            k -= 1; d = S.p - (S.iv[k][1] + 1); self.s = S.s if d % 2 == 0 else (C if S.s == B else B); self.k = k; self.side = 'R'
        self.steps += d
    def build(self, i, j):
        """cells of clusters i..j with their gaps, 3 margin cells on each side, the head next to cluster self.k."""
        k = self.k; parts = []; hp = None
        lb = i == 0; rb = j == len(self.cl) - 1
        # left margin
        first = self.cl[i][0]
        if lb: parts.append(b'\0\0\0')
        elif i == k and self.side == 'L': h = 1 - first; parts.append(bytes([1 - h, h, h])); hp = 2
        else: parts.append(bytes([1 - first, first, 1 - first]))
        pos = 3
        for x in range(i, j + 1):
            parts.append(self.cl[x]); pos += len(self.cl[x])
            if x < j:
                g = self.gap[x]; last = self.cl[x][-1]; nxt = self.cl[x + 1][0]
                if x + 1 == k and self.side == 'L':     # head on the last cell of this gap; cells before it already swept
                    b_ = alt(1 - last, g - 1) + bytes([1 - nxt]); hp = pos + g - 1
                elif x == k and self.side == 'R':       # head on the first cell of this gap; cells after it already swept
                    b_ = bytes([1 - last]) + bytes(reversed(alt(1 - nxt, g - 1))); hp = pos
                else:
                    b_ = alt(1 - last, g); assert g == 0 or b_[-1] != nxt, "gap parity"
                parts.append(b_); pos += g
        last = self.cl[j][-1]
        if rb: parts.append(b'\0\0\0')
        elif j == k and self.side == 'R': h = 1 - last; parts.append(bytes([h, h, 1 - h])); hp = pos
        else: parts.append(bytes([1 - last, last, 1 - last]))
        return (b''.join(parts), hp, self.s, lb, rb)
    def meet(self):
        i = j = self.k; TH = self.TH; cl = self.cl; gap = self.gap
        while True:
            while i > 0 and gap[i - 1] < TH: i -= 1
            while j < len(cl) - 1 and gap[j] < TH: j += 1
            key = self.build(i, j)
            r = self.memo.get(key)
            if r is None: r = local2(key, TH); self.memo[key] = r
            vlo, vhi, pex, s2, ex, st, ivs = r
            n = len(key[0])
            lo_t = min([vlo, pex] + [x for x, c in ivs]); hi_t = max([vhi, pex] + [x + len(c) - 1 for x, c in ivs])
            if i > 0 and lo_t < 3 - gap[i - 1] + 1: i -= 1; continue
            if j < len(cl) - 1 and hi_t > n - 4 + gap[j] - 1: j += 1; continue
            break
        self.uses[key] = self.uses.get(key, 0) + 1
        self.steps += st
        gl = gap[i - 1] if i > 0 else None; gr = gap[j] if j < len(cl) - 1 else None
        newcl = [c for x, c in ivs]
        newgap = [ivs[q + 1][0] - (ivs[q][0] + len(ivs[q][1])) for q in range(len(ivs) - 1)]
        if ivs:
            if gl is not None: gl += ivs[0][0] - 3
            if gr is not None: gr += (n - 4) - (ivs[-1][0] + len(ivs[-1][1]) - 1)
            cl[i:j + 1] = newcl
            gap[i:j] = newgap
            if gl is not None: gap[i - 1] = gl
            if gr is not None: gap[i + len(newcl) - 1] = gr
            first_abs = ivs[0][0]; last_abs = ivs[-1][0] + len(ivs[-1][1]) - 1
        else:   # the clusters vanished: the two neighbouring gaps join
            cl[i:j + 1] = []
            g = gl + gr + (n - 6); gap[i - 1:j + 1] = [g]
        # travel to the next cluster
        if ex == 'R':
            if ivs:
                # which new cluster is left of the exit point: the last one
                self.k = i + len(newcl); d = (last_abs + gr + 1) - 1 - pex
            else:
                self.k = i; d = (n - 4 + (gr if gr is not None else 0) + 1) - 1 - pex   # gr here is the old right gap
            self.s = RPH[(RSET[(s2, None)] if False else 0)][0] if False else self._adv(s2, key, r, d)
            self.side = 'L'
        else:
            if ivs: self.k = i - 1; d = pex - (first_abs - gl - 1) - 1
            else: self.k = i - 1; d = pex - (3 - gl - 1) - 1
            self.s = (s2 if d % 2 == 0 else (C if s2 == B else B)); self.side = 'R'
        assert d >= 0, d
        self.steps += d
    def _adv(self, s2, key, r, d):
        # phase of the right-moving head at the exit cell: read bit there is known from the state pair
        # s2 is one of A, B, D; A is ambiguous (reads 1 or 0), so recover the read bit from the stored exit record
        rd = r_exit_bit(key, r)
        return RPH[(RSET[(s2, rd)] + d) % 4][0]
    def run(self, maxsteps, report=None, every=None):
        nxt = self.steps
        while self.steps < maxsteps:
            self.meet()
            if report and self.steps >= nxt: report(self); nxt = self.steps + (every or maxsteps / 20)
    def tape(self):
        parts = []
        for x, c in enumerate(self.cl):
            parts.append(c)
            if x < len(self.gap):
                g = self.gap[x]; last = c[-1]; nxt = self.cl[x + 1][0]
                if x + 1 == self.k and self.side == 'L': parts.append(alt(1 - last, g - 1) + bytes([1 - nxt]))
                elif x == self.k and self.side == 'R': parts.append(bytes([1 - last]) + bytes(reversed(alt(1 - nxt, g - 1))))
                else: parts.append(alt(1 - last, g))
        return b''.join(parts)

_exbit = {}
def r_exit_bit(key, r):
    """the bit under the head at the exit of a meeting (needed to tell the two A phases apart)."""
    v = _exbit.get(key)
    if v is None:
        cells, hp, s, lb, rb = key
        n = len(cells); tape = [0] * CTX + list(cells) + [0] * CTX
        if not lb:
            for x in range(CTX - 1, -1, -1): tape[x] = 1 - tape[x + 1]
        if not rb:
            for x in range(CTX + n, len(tape)): tape[x] = 1 - tape[x - 1]
        p = CTX + hp
        for _ in range(r[5]):
            t = T[(s, tape[p])]; tape[p] = t[0]; p += t[1]; s = t[2]
        v = tape[p]; _exbit[key] = v
    return v

if __name__ == "__main__":
    N = float(sys.argv[1]); TH = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    ck = sys.argv[3] if len(sys.argv) > 3 else None
    if ck and os.path.exists(ck): S = pickle.load(open(ck, 'rb')); print("resumed at step %d" % S.steps)
    else: S = Sim2(TH)
    t0 = time.time(); last = [time.time()]
    def rep(S):
        print("steps %.4e  clusters %d  table entries %d  meetings %d  (%.0f s)" % (S.steps, len(S.cl), len(S.memo), sum(S.uses.values()), time.time() - t0), flush=True)
        if ck and time.time() - last[0] > 300:
            pickle.dump(S, open(ck + '.tmp', 'wb')); os.replace(ck + '.tmp', ck); last[0] = time.time()
    try: S.run(N, rep)
    except Halt: print("HALT near step", S.steps)
    tp = S.tape()
    print("final: steps %d, clusters %d, table entries %d, tape length %d, md5 %s" % (S.steps, len(S.cl), len(S.memo), len(tp), hashlib.md5(tp).hexdigest()))
    if ck: pickle.dump(S, open(ck, 'wb'))
