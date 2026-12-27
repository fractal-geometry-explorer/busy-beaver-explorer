"""Row jump for macro2.Sim2.  When the head works its way through a row of identical units, the same short cycle of
meetings repeats, shifted by one unit each time.  rowjump records one such cycle as a template (which clusters it
reads and writes, how much it adds to each gap, which gaps it crosses) and then applies it N times in one operation,
where N is as far as the guards hold (same clusters ahead, gaps in the same class mod 4 and wide enough).  Exact,
step count included: everything a meeting does is additive in the gap lengths.  Use Runner(S).advance()."""
import numpy as np
import macro2

class Runner:
    def __init__(self, S, maxp=12):
        self.S = S; self.sig = []; self.maxp = maxp; self.jumps = 0; self.jumped = 0; self.cool = 0; self.tick = 0
    def plain(self):
        S = self.S; k = S.k; n = len(S.cl)
        sg = (S.side, S.s, S.cl[k])
        S.meet()
        sig = self.sig; sig.append(sg + (S.k - k, len(S.cl) - n))
        if len(sig) > 4096: del sig[:-2 * self.maxp]
        return 1
    def find_period(self):
        sig = self.sig
        if len(sig) < 2 * self.maxp: return None
        last = sig[-1]
        for p in range(1, self.maxp + 1):
            if sig[-1 - p] == last and sig[-p:] == sig[-2 * p:-p]:
                sh = sum(x[3] for x in sig[-p:])
                if abs(sh) == 1 and all(x[4] == 0 for x in sig[-p:]): return p, sh
                return None
        return None
    def advance(self):
        """one meeting, or a whole row.  returns the number of meetings done."""
        if self.cool > 0: self.cool -= 1; return self.plain()
        self.tick += 1
        if self.tick & 7: return self.plain()      # look for a repeating cycle only every 8th meeting
        pr = self.find_period()
        if pr is None: return self.plain()
        p, sh = pr
        done, tpl = self.record(p, sh)
        if tpl is None: self.cool = 4 * p; return done
        nj = self.jump(tpl)
        if nj < 2: self.cool = 8 * p
        return done + nj * p
    def record(self, p, sh):
        S = self.S; cl = S.cl; gap = S.gap; TH = S.TH; x = S.k
        expect = self.sig[-p:]; side0 = S.side; s0 = S.s
        ms = []; recG = {}; cin = {}; W = {}; D = {}; Wc = {}; slack = {}; st0 = S.steps; done = 0
        for m in range(p):
            k = S.k; o = k - x
            if not (0 < k < len(cl) - 1 and gap[k - 1] >= TH and gap[k] >= TH): return done, None
            if (S.side, S.s, cl[k]) != expect[m][:3]: return done, None
            key = S.build(k, k); u = S.uses.get(key, 0); n0 = len(cl); gl = gap[k - 1]; gr = gap[k]; c_in = cl[k]
            self.plain(); done += 1
            if not (S.uses.get(key, 0) == u + 1 and len(cl) == n0 and self.sig[-1] == expect[m]): return done, None
            vlo, vhi, pex, s2, ex, st, ivs = S.memo[key]; n = len(key[0])
            lo_t = min([vlo, pex] + [y for y, c in ivs]); hi_t = max([vhi, pex] + [y + len(c) - 1 for y, c in ivs])
            Lmin = max(TH, 4 - lo_t); Rmin = max(TH, hi_t - n + 5)
            recG.setdefault(o - 1, gl); recG.setdefault(o, gr); cin.setdefault(o, c_in); W[o] = cl[k]
            slack[o - 1] = min(slack.get(o - 1, 1 << 60), gl - Lmin); slack[o] = min(slack.get(o, 1 << 60), gr - Rmin)
            D[o - 1] = D.get(o - 1, 0) + gap[k - 1] - gl; D[o] = D.get(o, 0) + gap[k] - gr
            q = o if S.k == k + 1 else o - 1          # the gap crossed on the way out
            if S.k not in (k + 1, k - 1): return done, None
            Wc[q] = Wc.get(q, 0) + 1
            ms.append(key)
        if S.k != x + sh or S.side != side0 or S.s != s0: return done, None
        for o in cin:   # a cluster read by the cycle is either fresh or was written by the cycle before
            if o + sh in W:
                if W[o + sh] != cin[o]: return done, None
            elif any(o + j * sh in W for j in range(2, 40)): return done, None
        return done, dict(p=p, sh=sh, keys=ms, recG=recG, cin=cin, W=W, D=D, Wc=Wc, slack=slack, Srec=S.steps - st0,
                          side=side0, s=s0)
    def jump(self, t):
        S = self.S; cl = S.cl; gap = S.gap; x = S.k; sh = t['sh']; ncl = len(cl)
        offs = list(t['cin']); qs = list(t['recG'])
        omin = min(offs); omax = max(offs)
        # cycles n = 0..Nmax-1 at bases x + n*sh must keep all touched clusters strictly inside the list
        Nmax = (x + omin - 1) + 1 if sh == -1 else (ncl - 2 - (x + omax)) + 1
        if Nmax < 2: return 0
        for o in offs:
            if cl[x + o] != t['cin'][o]: return 0
        def gslice(q, N):
            if sh == 1: return gap[x + q:x + q + N]
            a = x + q - (N - 1); return gap[a:x + q + 1][::-1]
        def cslice(o, N):
            if sh == 1: return cl[x + o:x + o + N]
            a = x + o - (N - 1); return cl[a:x + o + 1][::-1]
        ok = np.ones(Nmax, dtype=bool); E = {}
        for q in qs:
            g = np.array(gslice(q, Nmax), dtype=np.int64)
            inc = [t['D'].get(q + j * sh, 0) for j in range(1, 40)]
            P = np.zeros(Nmax, dtype=np.int64); cs = np.cumsum(inc); m = min(Nmax - 1, len(cs))
            P[1:1 + m] = cs[:m]; P[1 + m:] = cs[-1]
            e = g + P - t['recG'][q]; E[q] = e
            ok &= e >= -t['slack'][q]
            if q in t['Wc']: ok &= (e % 4 == 0)
        for o in offs:
            if o + sh not in t['W']:
                c = t['cin'][o]; ok &= np.fromiter((y == c for y in cslice(o, Nmax)), dtype=bool, count=Nmax)
        bad = np.flatnonzero(~ok)
        N = int(bad[0]) if len(bad) else Nmax
        if N < 2: return 0
        steps = N * t['Srec']
        for q, w in t['Wc'].items(): steps += w * int(E[q][:N].sum())
        for q, d in t['D'].items():
            if d:
                if sh == 1: a = x + q; b = a + N
                else: a = x + q - (N - 1); b = x + q + 1
                gap[a:b] = [v + d for v in gap[a:b]]
        for o in sorted(t['W'], reverse=(sh == 1)):
            if sh == 1: a = x + o; b = a + N
            else: a = x + o - (N - 1); b = x + o + 1
            cl[a:b] = [t['W'][o]] * N
        for key in t['keys']: S.uses[key] += N
        S.steps += steps; S.k = x + N * sh
        self.sig = []; self.jumps += 1; self.jumped += N * t['p']
        return N
