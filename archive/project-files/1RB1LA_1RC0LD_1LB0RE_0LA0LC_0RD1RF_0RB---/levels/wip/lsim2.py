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
        self.end = None      # tokens right of the last active D (None = not lifted: whole tape in G)
        self.steps = 0; self.rnd = 0; self.halted = False
        self.nconc = 0; self.nlift = 0

    # ---------------------------------------------------------------- whole-tape <-> lifted
    def full_stack(self):
        """fold the lifted part back into G (active runs as U groups, nothing expanded)"""
        G = self.G
        if self.end is None: return G
        for a, cnt in reversed(self.A): G.append(['U', a, cnt])
        for w, k in to_stack(['0', 2, '1', '0', '1', '0'] + self.end):
            if G and G[-1][0] == w and len(w) > 1 and G[-1][0] != 'U': G[-1][1] += k
            else: G.append([w, k])
        self.A = []; self.sumA = 0; self.kA = 0; self.end = None
        return G

    def expand_all(self):
        self.ensure_top(len(self.G) + 10, chunk=10**12)

    def lift(self):
        """from a whole-tape G take the end (tokens right of the last D near the top) and peel active D t^a"""
        G = self.G
        self.ensure_top(64)
        base = max(0, len(G) - 64)
        T = tokens([['1', 1], ['0', 1]] + [list(x) for x in G[base:]])[2:]
        idx = None
        for i in range(len(T) - 6, -1, -1):
            if T[i:i+6] == ['0', 2, '1', '0', '1', '0']: idx = i; break
        if idx is None or len(T) - idx - 6 > 12: return
        END = T[idx+6:]
        del G[base:]
        for w, k in to_stack(T[:idx]):
            if G and G[-1][0] == w and len(w) > 1: G[-1][1] += k
            else: G.append([w, k])
        self.end = END; self.A = []; self.sumA = 0; self.kA = 0
        self.peel()

    def strip_d(self):
        """remove the cells of one D from the top of G"""
        for _ in range(len(DCELLS)):
            Sim.pop(self.G, 'L')

    def peel(self):
        G = self.G
        while G and G[-1][0] == 'U' and G[-1][1] >= 2:
            _, a, cnt = G.pop(); self.addA(a, cnt)
        self.ensure_top(16)
        while G and G[-1][0] == '110' and G[-1][1] >= 2:
            a = G[-1][1]
            if cells_of(G, len(DCELLS), 1) != DCELLS: break
            G.pop(); self.strip_d(); self.addA(a, 1)
            while G and G[-1][0] == 'U' and G[-1][1] >= 2:
                _, a2, cnt = G.pop(); self.addA(a2, cnt)
            self.ensure_top(16)

    # G entries: raw rle-stack items [word, n], or ['U', a, cnt] = (D t^a)^cnt in tape order (frozen or not)
    def ensure_top(self, n, chunk=2048):
        """make the top n entries of G raw by expanding U groups from the top"""
        G = self.G
        while True:
            i = len(G) - 1; lim = max(0, len(G) - n)
            while i >= lim and G[i][0] != 'U': i -= 1
            if i < lim: return
            _, a, cnt = G[i]; c = min(cnt, chunk)
            items = to_stack((['0', 2, '1', '0', '1', '0', a]) * c)
            rest = G[i+1:]
            del G[i:]
            if cnt > c: G.append(['U', a, cnt - c])
            for w, k in items + rest:
                if G and G[-1][0] == w and len(w) > 1 and G[-1][0] != 'U': G[-1][1] += k
                else: G.append([w, k])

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
        parts0 = []; raw = []
        for x in self.G:
            if x[0] == 'U':
                if raw: parts0.append(fmt(parse(tokens(raw)))); raw = []
                parts0.append('[D t^%d]x%d' % (x[1], x[2]))
            else: raw.append(list(x))
        if raw: parts0.append(fmt(parse(tokens(raw))))
        s = ' '.join(parts0)
        if self.end is None: return s
        parts = [s]
        for a, cnt in reversed(self.A):
            parts.append('D t^%d' % a if cnt == 1 else '[D t^%d]x%d' % (a, cnt))
        parts.append('D ' + fmt(parse(self.end)) if self.end else 'D')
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
        for K in (64, 1024, 16384, 262144):
            self.ensure_top(K)
            base = 0 if K >= len(G) else len(G) - K
            if any(x[0] == 'U' for x in G[base:]): return None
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
            self._gbak = (base, G[base:])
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
        self.lifted_ok = False; self.conc_ok = False
        if self.end is not None and len(self.end) == 1 and isinstance(self.end[0], int) and self.end[0] >= 2:
            g = None
            for _ in range(5):
                g = self.gadget()
                if g is not None or self.halted or not self.kA: break
                self.unpeel()
            if self.halted: return
            if g is not None:
                k = self.kA; c = self.end[0] - 2
                self.steps += 8*c + 16 + 23*(k+1) + 3*self.sumA + g + 45*(k+1) + 5*(self.sumA - 2*k)
                self.push_t(2); self.end[0] -= 1; self.rnd += 1; self.nlift += 1
                self.peel()
                self.lifted_ok = True
                return
        extra = 0
        if self.end is not None:
            if self.tele_round(min(4, self.kA)): return
            if self.halted: return
            self.nfull = getattr(self, 'nfull', 0) + 1
            extra = 7 * self.kA + 64
            self.unfold_raw()
        self.top_round(extra)

    def unfold_raw(self):
        """fold the lifted part back into G with the active runs expanded (raw), for a concrete round"""
        G = self.G
        for a, cnt in reversed(self.A):
            for w, k in to_stack((['0', 2, '1', '0', '1', '0', a]) * cnt):
                if G and G[-1][0] == w and len(w) > 1 and G[-1][0] != 'U': G[-1][1] += k
                else: G.append([w, k])
        for w, k in to_stack(['0', 2, '1', '0', '1', '0'] + self.end):
            if G and G[-1][0] == w and len(w) > 1 and G[-1][0] != 'U': G[-1][1] += k
            else: G.append([w, k])
        self.A = []; self.sumA = 0; self.kA = 0; self.end = None

    def top_round(self, extra=0):
        """concrete round when the whole tape is G (no lifted end); runs on the top of G only"""
        if self.end is not None: self.full_stack()
        G = self.G
        for K in (256 + extra, 4096 + extra, 65536 + extra, (1 << 20) + extra, None):
            if K is None: self.expand_all(); base = 0
            else:
                self.ensure_top(K)
                base = 0 if K >= len(G) else len(G) - K
                if any(x[0] == 'U' for x in G[base:]): continue
            top = [list(x) for x in G[base:]]
            S = Sim(); S.L = top; S.R = []; S.q = EST; S.d = 1
            first = True; mn = len(top); deep = False
            while True:
                if len(S.L) < mn: mn = len(S.L)
                if not first and not S.R and S.d == 1 and S.q == EST: break
                if S.d == -1 and not S.L and base > 0: deep = True; break
                first = False
                if S.step() == 'H': self.halted = True; break
            if deep: continue
            del G[base:]
            for w, n in S.L:
                if G and G[-1][0] == w and len(w) > 1: G[-1][1] += n
                else: G.append([w, n])
            self.steps += S.steps
            if self.halted: return
            self.rnd += 1; self.nconc += 1
            self.depth = len(top) - mn + 1
            self.lift()
            self.conc_ok = True
            return

    def tele_round(self, j):
        """concrete round on the last j active runs and the end; the left sweep through the remaining active runs
        and G is done by mid_lift (lean/Many.lean): head in D reading the 1 right of the mid region, 010010 on its
        right -> gadget on G, G := G' t^2, cost costL + g + costR of the remaining runs."""
        A = self.A
        # split off the j runs nearest the end (A[0] nearest the end)
        near = []; i = 0
        while len(near) < j:
            a, cnt = A[i]; take = min(cnt, j - len(near)); near += [a] * take
            i += 1 if take == cnt else 0
            if take < cnt: break
        restA = [list(x) for x in A]
        need = j; ii = 0
        while need:
            c = min(restA[ii][1], need); restA[ii][1] -= c; need -= c
            if restA[ii][1] == 0: ii += 1
        restA = [x for x in restA if x[1] > 0]
        n = self.kA - j; sumr = self.sumA - sum(near)
        toks = []
        for a in reversed(near): toks += [a, '0', 2, '1', '0', '1', '0']
        toks += self.end
        # the first 6 cells of the right part as single cells, so that the head stops on each of them
        pre = []; rest = list(toks)
        while len(pre) < 6 and rest:
            x = rest.pop(0)
            if isinstance(x, int):
                if x > 1: rest.insert(0, x - 1)
                pre += list('110')
            else: pre.append(x)
        while len(pre) > 6:
            c = pre.pop()
            rest.insert(0, c)
        L0 = [[c, 1] for c in pre]
        for w, k in to_stack(rest):
            L0.append([w, k])
        S = Sim(); S.L = L0; S.R = []; S.q = EST; S.d = 1
        first = True; tele = 0; baks = []
        def fail():
            for base, old in reversed(baks):
                del self.G[base:]; self.G.extend(old)
            return False
        while True:
            if not first and not S.R and S.d == 1 and S.q == EST: break
            first = False
            if S.d == -1 and len(S.L) <= 3:
                cells = ''.join(w * k for w, k in S.L)
                if 1 < len(cells) <= 6 and any(len(w) > 1 for w, k in S.L):
                    S.L = [[c, 1] for c in cells]
                if cells == '' or (cells == '1' and S.q == DST):
                    if cells != '1':
                        if getattr(self, 'debug', False): print('TFAIL boundary', self.rnd, j, 'q', 'ABCDEF'[S.q], 'R', ''.join(w*k for w, k in reversed(S.R[-8:]))[:30], flush=True)
                        return fail()
                    six = ''.join(Sim.pop(S.R, 'R') for _ in range(6))
                    if six != '010010':
                        if getattr(self, 'debug', False): print('TFAIL six', self.rnd, j, six, flush=True)
                        return fail()
                    oldlen = len(self.G)
                    g = self.gadget()
                    if g is None:
                        if getattr(self, 'debug', False): print('TFAIL gadget', self.rnd, j, flush=True)
                        return fail()
                    baks.append(self._gbak)
                    self.push_t(2)
                    S.steps += 23*(n+1) + 3*sumr + g + 45*(n+1) + 5*(sumr - 2*n)
                    S.L = [['0', 1]]; S.d = 1; S.q = DST; tele += 1
                    continue
            if S.step() == 'H':
                self.halted = True; return fail()
            if S.steps > 10**9: return fail()
            self._it = getattr(self, '_it', 0) + 1
            if self._it % 2000000 == 0 and getattr(self, 'debug', False):
                print('TELE LOOP', self.rnd, j, tele, 'q', S.q, 'd', S.d, 'L', S.L[-6:], len(S.L), 'R', S.R[-6:], len(S.R), flush=True)
        if not tele and n + 1 > 0:
            # the head never reached the mid region: fine only if the mid really was untouched
            pass
        T = tokens([['1', 1], ['0', 1]] + S.L)[2:]
        self.steps += S.steps; self.rnd += 1; self.ntele = getattr(self, 'ntele', 0) + 1
        # does the right part fit  a D a D ... D e ?
        pairs = []; p = 0; okfit = True
        while p + 7 <= len(T) and isinstance(T[p], int) and T[p] >= 2 and T[p+1:p+7] == ['0', 2, '1', '0', '1', '0']:
            pairs.append(T[p]); p += 7
        END = T[p:]
        if len(END) > 12 or any(END[i:i+6] == ['0', 2, '1', '0', '1', '0'] for i in range(len(END))): okfit = False
        if okfit and not pairs and restA == [] and False: pass
        if okfit:
            self.conc_ok = True
            if not tele: self.depth = 1
            self.A = []; self.sumA = 0; self.kA = 0
            for a in reversed(pairs): self.addA(a, 1)
            for a, cnt in restA: self.addA(a, cnt)
            self.end = END
            return True
        # fold the remaining active runs into G as U groups, then the right part, and lift again
        G = self.G
        G += to_stack(['0', 2, '1', '0', '1', '0'])[:0]
        for a, cnt in reversed(restA): G.append(['U', a, cnt])
        G += to_stack(['0', 2, '1', '0', '1', '0'])
        for w, k in S.L:
            if G and G[-1][0] == w and len(w) > 1: G[-1][1] += k
            else: G.append([w, k])
        self.A = []; self.sumA = 0; self.kA = 0; self.end = None
        self.lift()
        return True

    def peel_fix(self):
        """after a teleport round G may end with D t^a again (the first run right of G): move it into A"""
        pass

    def start(self):
        """run from blank tape to the first snapshot"""
        S = Sim()
        while True:
            S.step()
            if not S.R and S.d == 1 and S.q == EST: break
        self.G = S.L; self.steps = S.steps; self.rnd = 1; self.lift()

    def tape_tokens(self):
        G = []
        for x in self.G:
            if x[0] == 'U': G += to_stack((['0', 2, '1', '0', '1', '0', x[1]]) * x[2])
            else: G.append(list(x))
        if self.end is not None:
            for a, cnt in reversed(self.A):
                for _ in range(cnt): G += to_stack(['0', 2, '1', '0', '1', '0', a])
            G += to_stack(['0', 2, '1', '0', '1', '0'] + self.end)
        return tokens(G)

    def block_jump(self, bh, K, target, W=64):
        """skip m identical periods in which the window on top of G is the same, G loses the same block of b items
        just below the window and A gains the same runs (trusted, like the cycle jumps)"""
        G = self.G; n = len(G)
        key = (K, tuple((w, n_) for w, n_ in G[n-K:]))
        below = tuple((w, n_) for w, n_ in G[max(0, n-K-W):n-K])
        H = bh.setdefault(key, []); H.append((self.rnd, self.steps, self.end[0], n, self.kA, below, self.tailA(64))); del H[:-4]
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
        if b > 0:
            self.ensure_top(K + b * 2100 + 8)
            n = len(G)
        blk = G[n-K-b:n-K]
        if b == 0:
            if de >= 0 or c == 0: return False
            m = 10**30
        else:
            m = 0; j = n - K
            while j - b >= 0 and G[j-b:j] == blk and m < 2100: m += 1; j -= b
            m -= 4
        if de < 0: m = min(m, (self.end[0] - 2 - 4*(-de)) // (-de) - 1)
        if target is not None: m = min(m, (target - self.rnd) // P)
        if m < 2: return False
        del G[n-K-m*b:n-K]
        seg = list(segs[0])
        if len(set(seg)) == 1: self.addA(seg[0], m * len(seg))
        else:
            for _ in range(m):
                for a in seg: self.addA(a, 1)
        self.end[0] += m * de; D = s1 - s2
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
            self.ensure_top(K + 80)
            K = min(len(self.G), K)
            top = self.G[len(self.G)-K:]
            if self.lifted_ok and self.block_jump(bh, K, targets[ti] if ti < len(targets) else None):
                hist = {}; continue
            endsk = None if self.end is None else tuple('#' if isinstance(x, int) else x for x in self.end)
            sk = (tuple(w for w, n in top), self.kA, endsk)
            v = [n for w, n in top] + ([x for x in self.end if isinstance(x, int)] if self.end is not None else [])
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
            if self.end is not None:
                q = K
                for ii, x in enumerate(self.end):
                    if isinstance(x, int): self.end[ii] = v2[q]; q += 1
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
