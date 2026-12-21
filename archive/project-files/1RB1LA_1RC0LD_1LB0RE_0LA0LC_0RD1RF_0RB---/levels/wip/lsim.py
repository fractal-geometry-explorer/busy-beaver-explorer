"""Lifted exact simulator of 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB--- (NOTES.md, 14 Dec).

Snapshot (head in E right of the tape) written as  G D t^a_k D ... t^a_1 D t^e  (tape order), every a_i >= 2, e >= 2.
By round_lift (lean/Many.lean) one round is: the gadget on G (the head, in D, reads a 1 right of G and comes back,
in D, having written 0 there: G -> G'), then G := G' t^2, e := e - 1, and the step count is
  8(e-2) + 16 + costL + g + costR,  costL = 23(k+1) + 3*sum a_i,  costR = 45(k+1) + 5*sum(a_i - 2).
Only the gadget is simulated (rle.Sim on the top of G); the active runs a_i are never touched.  Rounds that do not
fit (e < 2, or the gadget does not come back in the right form) run concretely on the whole tape.
Cycle jumps (as in levelsim.py, trusted) on the top of G, with k and the sums of a fixed.
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rle import Sim, tokens
from levelsim import to_stack, parse, fmt

DST = 3   # state D
EST = 4   # state E
DCELLS = "0110110" + "1010"

def cells_of(stk, k, skip=0):
    """last k cells of a stack (absolute order) as a string, or fewer if the stack is short; also returns how many
    stack items were used"""
    out = []; n = 0; i = len(stk) - 1 - skip
    while i >= 0 and n < k:
        w, c = stk[i]
        for _ in range(c):
            out.append(w); n += len(w)
            if n >= k: break
        i -= 1
    s = "".join(reversed(out))
    return s[-k:] if len(s) >= k else s

class LSim:
    def __init__(self):
        S = Sim()
        self.G = []          # stack of G (absolute order)
        self.A = []          # active runs a_i, nearest the end first, run-length encoded [[a, count], ...]
        self.sumA = 0; self.kA = 0
        self.e = None        # end run, None = not in lifted form (whole tape in G, end included)
        self.steps = 0; self.rnd = 0; self.halted = False
        self.nconc = 0; self.nlift = 0

    # ---------------------------------------------------------------- whole-tape <-> lifted
    def full_stack(self):
        L = [list(x) for x in self.G] if False else self.G
        if self.e is None: return L
        for a, cnt in reversed(self.A):
            for _ in range(cnt): L += to_stack(['0', 2, '1', '0', '1', '0', a])
        L += to_stack(['0', 2, '1', '0', '1', '0', self.e])
        self.A = []; self.sumA = 0; self.kA = 0; self.e = None
        return L

    def lift(self):
        """from a whole-tape G (end included) take the end run e and peel active D t^a off the right"""
        G = self.G
        if not G or G[-1][0] != '110' or G[-1][1] < 2: return
        if not False: pass
        e = G[-1][1]
        if cells_of(G, len(DCELLS), 1) != DCELLS: return
        G.pop(); self.strip_d(); self.e = e; self.A = []; self.sumA = 0; self.kA = 0
        self.peel()

    def strip_d(self):
        """remove the cells of one D from the top of G"""
        for _ in range(len(DCELLS)):
            Sim.pop(self.G, 'L')

    def peel(self):
        G = self.G
        while G and G[-1][0] == '110' and G[-1][1] >= 2:
            a = G[-1][1]
            if cells_of(G, len(DCELLS), 1) != DCELLS: break
            G.pop(); self.strip_d(); self.addA(a, 1)

    def addA(self, a, cnt):
        if self.A and self.A[-1][0] == a: self.A[-1][1] += cnt
        else: self.A.append([a, cnt])
        self.sumA += a * cnt; self.kA += cnt

    def tailA(self, k):
        out = []; i = len(self.A) - 1
        while i >= 0 and len(out) < k:
            a, cnt = self.A[i]; out.extend([a] * min(cnt, k - len(out))); i -= 1
        return tuple(reversed(out))

    def compact(self):
        s = fmt(parse(tokens([list(x) for x in self.G])))
        if self.e is None: return s
        parts = [s]
        for a, cnt in reversed(self.A):
            parts.append('D t^%d' % a if cnt == 1 else '[D t^%d]x%d' % (a, cnt))
        parts.append('D t^%d' % self.e)
        return ' '.join(parts)

    def unpeel(self):
        a = self.A[-1][0]; self.A[-1][1] -= 1; self.sumA -= a; self.kA -= 1
        if self.A[-1][1] == 0: self.A.pop()
        self.G += to_stack(['0', 2, '1', '0', '1', '0', a])

    # ---------------------------------------------------------------- rounds
    def gadget(self, cap=10**7):
        """run the gadget on the top of G; on success replace G by G' and return its step count, else None
        (G unchanged)"""
        G = self.G
        for K in (64, 1024, 16384, None):
            base = 0 if K is None or K >= len(G) else len(G) - K
            top = [list(x) for x in G[base:]]
            S = Sim(); S.L = top; S.R = [['1', 1]]; S.q = DST; S.d = 1
            ok = None; deep = False; mn = len(top)
            while S.steps < cap:
                if len(S.L) < mn: mn = len(S.L)
                if S.d == 1 and not S.R:
                    ok = S.q == DST; break
                if S.d == -1 and not S.L and base > 0: deep = True; break
                r = S.step()
                if r == 'H': self.halted = True; ok = False; break
            if deep: continue
            if not ok: return None
            c = Sim.pop(S.L, 'L')
            if c != '0': return None
            self.depth = len(top) - mn + 1
            del G[base:]
            for w, n in S.L:
                if G and G[-1][0] == w and len(w) > 1: G[-1][1] += n
                else: G.append([w, n])
            return S.steps
        return None

    def push_t(self, n):
        G = self.G
        if G and G[-1][0] == '110': G[-1][1] += n
        else: G.append(['110', n])

    def round(self):
        if self.e is not None and self.e >= 2:
            while True:
                g = self.gadget()
                if g is not None: break
                if self.halted: return
                if not self.kA: g = None; break
                self.unpeel()
            if g is not None:
                k = self.kA; c = self.e - 2
                self.steps += 8*c + 16 + 23*(k+1) + 3*self.sumA + g + 45*(k+1) + 5*(self.sumA - 2*k)
                self.push_t(2); self.e -= 1; self.rnd += 1; self.nlift += 1
                self.peel()
                self.lifted_ok = True; self.conc_ok = False
                return
        self.lifted_ok = False
        self.conc_ok = False
        # concrete round on the whole tape
        L = self.full_stack()
        S = Sim(); S.L = L; S.R = []; S.q = EST; S.d = 1; S.steps = 0
        first = True; mn = len(L); n0 = len(L)
        while True:
            if len(S.L) < mn: mn = len(S.L)
            if not first and not S.R and S.d == 1 and S.q == EST: break
            first = False
            if S.step() == 'H': self.halted = True; self.G = S.L; return
        self.G = S.L; self.steps += S.steps; self.rnd += 1; self.nconc += 1
        self.depth = len(S.L) - mn + 1
        self.lift()
        self.conc_ok = self.e is None

    def start(self):
        """run from blank tape to the first snapshot"""
        S = Sim()
        while True:
            S.step()
            if not S.R and S.d == 1 and S.q == EST: break
        self.G = S.L; self.steps = S.steps; self.rnd = 1; self.lift()

    def tape_tokens(self):
        G = [list(x) for x in self.G]
        if self.e is not None:
            for a, cnt in reversed(self.A):
                for _ in range(cnt): G += to_stack(['0', 2, '1', '0', '1', '0', a])
            G += to_stack(['0', 2, '1', '0', '1', '0', self.e])
        return tokens(G)

    def block_jump(self, bh, K, target, W=64):
        """skip m identical periods in which the window on top of G is the same, G loses the same block of b items
        just below the window and A gains the same runs (trusted, like the cycle jumps)"""
        G = self.G; n = len(G)
        key = (K, tuple((w, n_) for w, n_ in G[n-K:]))
        below = tuple((w, n_) for w, n_ in G[max(0, n-K-W):n-K])
        H = bh.setdefault(key, []); H.append((self.rnd, self.steps, self.e, n, self.kA, below, self.tailA(64))); del H[:-4]
        if len(H) < 4: return False
        P = H[3][0] - H[2][0]
        if P <= 0 or H[2][0] - H[1][0] != P or H[1][0] - H[0][0] != P: return False
        b = H[2][3] - H[3][3]
        if b < 0 or b > W // 2 or any(H[i][3] - H[i+1][3] != b for i in range(3)): return False
        c = H[3][4] - H[2][4]
        if c < 0 or any(H[i+1][4] - H[i][4] != c for i in range(3)): return False
        de = H[3][2] - H[2][2]
        if any(H[i+1][2] - H[i][2] != de for i in range(3)): return False
        if any(H[i][5] != H[3][5] for i in range(3)): return False
        s1 = H[3][1]-H[2][1]; s2 = H[2][1]-H[1][1]; s3 = H[1][1]-H[0][1]
        if s1 - s2 != s2 - s3: return False
        if c > 64: return False
        segs = [H[i+1][6][len(H[i+1][6]) - c:] if c else () for i in range(3)]
        if any(len(sg) != c for sg in segs): return False
        if segs[0] != segs[1] or segs[1] != segs[2]: return False
        blk = G[n-K-b:n-K]
        if b == 0:
            if de >= 0 or c == 0: return False
            m = 10**30
        else:
            m = 0; j = n - K
            while j - b >= 0 and G[j-b:j] == blk: m += 1; j -= b
            m -= 4
        if de < 0: m = min(m, (self.e - 2 - 4*P*(-de)) // (-de) - 1)
        if target is not None: m = min(m, (target - self.rnd) // P)
        if m < 2: return False
        del G[n-K-m*b:n-K]
        seg = list(segs[0])
        if len(set(seg)) == 1: self.addA(seg[0], m * len(seg))
        else:
            for _ in range(m):
                for a in seg: self.addA(a, 1)
        self.e += m * de; D = s1 - s2
        self.steps += m*s1 + D*m*(m+1)//2; self.rnd += m*P; self.nbj += 1
        bh.clear()
        return True

    def run(self, maxsteps, targets=(), wall=None, log=None, jumps=True):
        """rounds with cycle jumps on the top of G; never jumps over a round in targets (sorted list)"""
        hist = {}; bh = {}; t0 = time.time(); self.njump = 0; self.nbj = 0; self.depth = 1; dq = []
        ti = 0; targets = sorted(targets)
        while not self.halted and self.steps < maxsteps and (wall is None or time.time() - t0 < wall):
            self.round()
            if log: log(self)
            while ti < len(targets) and targets[ti] < self.rnd: ti += 1
            if not jumps or not (self.lifted_ok or self.conc_ok): hist = {}; dq = []; bh = {}; continue
            dq.append(self.depth); del dq[:-4]
            K = min(len(self.G), max(dq) + 3)
            top = self.G[len(self.G)-K:]
            if self.lifted_ok and self.block_jump(bh, K, targets[ti] if ti < len(targets) else None):
                hist = {}; continue
            sk = (tuple(w for w, n in top), self.kA, self.e is None)
            v = [n for w, n in top] + ([self.e] if self.e is not None else [])
            H = hist.setdefault(sk, []); H.append((self.rnd, v, self.steps)); del H[:-4]
            if len(H) < 4: continue
            P = H[3][0] - H[2][0]
            if H[2][0] - H[1][0] != P or H[1][0] - H[0][0] != P: continue
            d1 = [a - b for a, b in zip(H[3][1], H[2][1])]
            if any(d1[i] != H[2][1][i] - H[1][1][i] or d1[i] != H[1][1][i] - H[0][1][i] for i in range(len(d1))): continue
            if all(x == 0 for x in d1): continue
            s1 = H[3][2]-H[2][2]; s2 = H[2][2]-H[1][2]; s3 = H[1][2]-H[0][2]
            if s1 - s2 != s2 - s3: continue
            m = None
            for i, dd in enumerate(d1):
                if dd < 0:
                    mm = (v[i] - 4*(-dd) - 4) // (-dd); m = mm if m is None else min(m, mm)
            if m is None or m < 2: continue
            if ti < len(targets): m = min(m, (targets[ti] - self.rnd) // P)
            if m < 1: continue
            Dd = s1 - s2
            v2 = [a + m*dd for a, dd in zip(v, d1)]
            for j in range(K): top[j][1] = v2[j]
            if self.e is not None: self.e = v2[-1]
            self.steps += m*s1 + Dd*m*(m+1)//2; self.rnd += m*P; self.njump += 1
            hist[sk] = []
        return self

if __name__ == "__main__" and sys.argv[1] == 'big':
    # compare with the GEN / sampled events of the exact run (levelsim, gensweep job)
    ev = []
    for line in open(sys.argv[2]):
        p = line.split(None, 2)
        if len(p) == 3 and p[0].isdigit(): ev.append((int(p[0]), p[2].replace('GEN ', '').strip()))
    maxr = int(float(sys.argv[3]))
    ev = [x for x in ev if x[0] <= maxr and '...' not in x[1]]
    want = dict(ev); got = {}
    def log(X):
        if X.rnd in want: got[X.rnd] = fmt(parse(X.tape_tokens()))
    X = LSim(); X.start(); t0 = time.time()
    X.run(1e300, targets=list(want), log=log, wall=float(sys.argv[4]))
    ok = sum(1 for r in got if got[r] == want[r]); bad = [r for r in got if got[r] != want[r]]
    print('rnd', X.rnd, 'steps %.4e' % X.steps, 'jumps', X.njump, 'lift', X.nlift, 'conc', X.nconc, 'events checked', len(got), 'of', len([r for r in want if r <= X.rnd]), 'ok', ok, 'bad', bad[:5], 'time %.0f' % (time.time()-t0))
    for r in bad[:2]: print(r, '\n ', want[r][:300], '\n ', got[r][:300])
elif __name__ == "__main__":
    import levelsim as LS
    N = int(sys.argv[1])
    X = LSim(); X.start()
    ref = {}
    def log(r, s, g): ref[r] = (s, fmt(g))
    t0 = time.time()
    LS.run(1e300, maxrounds=N, log=log)
    t1 = time.time()
    bad = 0
    while X.rnd < N and not X.halted:
        X.round()
        if X.rnd in ref:
            f = fmt(parse(X.tape_tokens()))
            if ref[X.rnd] != (X.steps, f):
                bad += 1
                if bad < 4: print('MISMATCH', X.rnd, ref[X.rnd][0], X.steps, '\n ', ref[X.rnd][1][:300], '\n ', f[:300])
    print('rounds', X.rnd, 'steps', X.steps, 'lift', X.nlift, 'conc', X.nconc, 'checked', sum(1 for r in ref if r <= X.rnd), 'bad', bad, 'times %.1f %.1f' % (t1-t0, time.time()-t1))
