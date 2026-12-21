"""n-gram closure of the E0 case table (abstract interpretation)."""
import os, sys, itertools, pickle, collections, subprocess, time
from fit import *

MOD = {'Z': int(os.environ.get('MZ', 2)), 'O': int(os.environ.get('MO', 2)), 'T': int(os.environ.get('MT', 1))}
def acls(k, n):
    return n if n < 4 else ('m', n % MOD[k])
def creps(k, r):
    return [n for n in range(4, 4 + 3 * MOD[k] + 2) if n % MOD[k] == r][:3]
def reps(k, c):
    if isinstance(c, int): return [c]
    return creps(k, c[1])
def absr(runs):  # runs list -> abstract tuple
    return tuple((k, acls(k, n)) for k, n in runs)

def inst(tokens, vals):
    """concrete runs (LtoR) from symtm tokens (no Ctx/Blank) with variable values."""
    bits_runs = []
    def add(k, n):
        if n <= 0: return
        if bits_runs and bits_runs[-1][0] == k: bits_runs[-1][1] += n
        else: bits_runs.append([k, n])
    for t in tokens:
        if isinstance(t, int): add('O' if t else 'Z', 1)
        elif isinstance(t, Rep):
            n = t.n.k + sum(a * vals[v] for v, a in t.n.c.items())
            w = t.word
            if w in ((1,), (1, 1), (1, 1, 1, 1)): add('O', n * len(w))
            elif w in ((0,), (0, 0), (0, 0, 0, 0)): add('Z', n * len(w))
            elif w == (1, 0): add('T', n)
            elif w == (1, 0, 1, 0): add('T', 2 * n)
            elif w == (0, 1):
                if n: add('Z', 1); add('T', n - 1); add('O', 1)
            elif w == (0, 1, 0, 1):
                if n: add('Z', 1); add('T', 2 * n - 1); add('O', 1)
            else:
                for _ in range(n):
                    for b in w: add('O' if b else 'Z', 1)
        else:
            raise ValueError(t)
    return [tuple(r) for r in bits_runs]

class Closure:
    def __init__(self, tab, n=3, W=9, vmax=5, K=None):
        self.tab, self.n, self.W, self.vmax = tab, n, W, vmax
        self.K = K or n - 1
        self.parent = {}
        self.res_cache = {}; self.seam_cache = {}
        self.added = 0
    # sides: tuples from the head outward ending with 'E'
    def case_results(self, c):
        if c.id in self.res_cache: return self.res_cache[c.id]
        vs = sorted(set(p[4] for p in c.lp + c.rp if p[1] == 'var'))
        fl = c.fin.left; fr = c.fin.right
        lctx = not isinstance(fl[0], Blank); rctx = not isinstance(fr[-1], Blank)
        out = set()
        for vals in itertools.product(range(max(self.vmax, 3 * max(MOD.values())) + 1), repeat=len(vs)):
            d = dict(zip(vs, vals))
            L = canon(inst(fl[1:], d)); R = canon(inst(fr[:-1], d))
            if not lctx:
                while L and L[0][0] == 'Z': L = L[1:]
            if not rctx:
                while R and R[-1][0] == 'Z': R = R[:-1]
            out.add((absr(L[::-1]), absr(R)))
        self.res_cache[c.id] = (out, lctx, rctx)
        return self.res_cache[c.id]
    def seam(self, win, tail, left):
        """win: abstract runs from head outward (no E), tail: abstract from seam outward ending with 'E'."""
        key = (win[-3:], tail[:3], left)
        if key not in self.seam_cache:
            wpart = win[-3:]; tpart = [t for t in tail[:3] if t != 'E']
            ended = 'E' in tail[:3]
            res = set()
            seq = list(wpart) + tpart   # from head outward
            for vals in itertools.product(*[reps(k, c) for k, c in seq]):
                runs = [(k, v) for (k, _), v in zip(seq, vals)]
                ltor = runs[::-1] if left else runs
                cc = canon(ltor)
                if ended:
                    if left:
                        while cc and cc[0][0] == 'Z': cc = cc[1:]
                    else:
                        while cc and cc[-1][0] == 'Z': cc = cc[:-1]
                out = cc[::-1] if left else cc
                res.add(absr(out))
            self.seam_cache[key] = res
        res = self.seam_cache[key]
        rest = tail[3:] if len(tail) > 3 else ()
        if 'E' in tail[:3]: rest = ('E',)
        return [tuple(win[:-3]) + r + tuple(rest) if 'E' not in r else None for r in res]

    def extend(self, top, G, k):
        out = []; stack = [top]; n = self.n
        while stack:
            t = stack.pop()
            if len(t) >= k or t[-1] == 'E': out.append(t); continue
            ctx = t[-(n - 1):]
            for nxt in G.get(ctx, ()):
                stack.append(t + (nxt,))
        return out
    def grams(self, side):
        n = self.n; out = set()
        s = side
        for i in range(len(s) - n + 2):
            g = s[i:i + n]
            if len(g) == n or (g and g[-1] == 'E'): out.add(g)
        return out
    def match(self, c, aL, aR):
        def side(pat, a, ended):
            if len(a) - 1 < len(pat) and a[-1] == 'E' and len(a) - 1 != len(pat): return False
            if ended and not (len(a) - 1 == len(pat) and a[-1] == 'E'): return False
            if len(a) < len(pat): return None
            for p, x in zip(pat, a):
                if x == 'E': return False
                if p[0] != x[0]: return False
                if p[1] == 'lit':
                    if x[1] != p[2]: return False
                else:
                    if not isinstance(x[1], tuple) or x[1][1] % p[3] != p[2] % p[3]: return False
            return True
        a = side(list(reversed(c.lp)), aL, c.le)
        b = side(c.rp, aR, c.re)
        return a and b
    def concrete(self, aL, aR):
        L = [(k, reps(k, c)[0]) for k, c in aL if k != 'E' and aL != 'E']
        R = [(k, reps(k, c)[0]) for k, c in aR if k != 'E']
        return L[::-1], R
    def step(self, aL, aR):
        """aL, aR extended sides. Returns list of successor (aL, aR) or a string on failure."""
        hit = None
        for c in self.tab.cases:
            if self.match(c, aL, aR): hit = c; break
        if hit is None:
            if aL[-1] != 'E' and len(aL) < self.W or aR[-1] != 'E' and len(aR) < self.W:
                return 'short'
            L, R = self.concrete([x for x in aL if x != 'E'], [x for x in aR if x != 'E'])
            lend = aL[-1] == 'E'; rend = aR[-1] == 'E'
            c, err = build_case(L, lend, R, rend, self.tab.T)
            if c is None: return f'no case ({err}) for {aL} | {aR}'
            c.hits = 0; c.first = -1; c.id = len(self.tab.cases)
            if not self.match(c, aL, aR): return f'new case too specific for {aL} | {aR}: {c.lp} {c.rp}'
            self.tab.cases.append(c); self.added += 1
            print('  added case', c.id, fmt(c), flush=True)
            hit = c
        return self.apply(hit, aL, aR)

    def match_part(self, c, aL, aR):
        """True/False, or 'L'/'R' if that side is too short to decide."""
        def side(pat, a, ended):
            for i, p in enumerate(pat):
                if i >= len(a): return 'short'
                x = a[i]
                if x == 'E': return False
                if p[0] != x[0]: return False
                if p[1] == 'lit':
                    if x[1] != p[2]: return False
                else:
                    if not isinstance(x[1], tuple) or x[1][1] % p[3] != p[2] % p[3]: return False
            if ended:
                if len(a) == len(pat): return 'short'
                return a[len(pat)] == 'E'
            return True
        a = side(list(reversed(c.lp)), aL, c.le)
        if a is False: return False
        b = side(c.rp, aR, c.re)
        if b is False: return False
        if a == 'short': return 'L'
        if b == 'short': return 'R'
        return True
    def find(self, aL, aR):
        need = None
        for c in self.tab.cases:
            r = self.match_part(c, aL, aR)
            if r is True: return c, None
            if r and need is None: need = r
        return None, need

    def run(self, frames0, max_iter=10**7, log=print):
        n = self.n
        GL = collections.defaultdict(set); GR = collections.defaultdict(set)
        def addg(G, side):
            new = False
            for g in self.grams(side):
                if g[-1] not in G[g[:-1]]: G[g[:-1]].add(g[-1]); new = True
            return new
        tops = set()
        for aL, aR in frames0:
            addg(GL, aL); addg(GR, aR); tops.add((aL[:self.K], aR[:self.K]))
        todo = list(tops); seen = set(tops); it = 0; t0 = time.time()
        while todo:
            it += 1
            if it > max_iter: return 'too many'
            if it % 500 == 0: log(f'  it {it} seen {len(seen)} todo {len(todo)} grams {sum(map(len,GL.values()))} {sum(map(len,GR.values()))} cases {len(self.tab.cases)} {time.time()-t0:.0f}s', flush=True)
            tl, tr = todo.pop()
            grew = False
            stack = [(tl, tr)]
            while stack:
                aL, aR = stack.pop()
                c, need = self.find(aL, aR)
                if c is None:
                    canL = aL[-1] != 'E' and len(aL) < self.W
                    canR = aR[-1] != 'E' and len(aR) < self.W
                    if need == 'L' and canL or (need is None and canL):
                        for nx in GL.get(aL[-(n-1):], ()): stack.append((aL + (nx,), aR))
                        continue
                    if need == 'R' and canR or (need is None and canR):
                        for nx in GR.get(aR[-(n-1):], ()): stack.append((aL, aR + (nx,)))
                        continue
                    if canL:
                        for nx in GL.get(aL[-(n-1):], ()): stack.append((aL + (nx,), aR))
                        continue
                    r = self.step(aL, aR)
                    if isinstance(r, str): self.fail = (tl, tr, aL, aR); return r
                else:
                    if aL[-1] != 'E' and len(aL) < len(c.lp) + n - 1:
                        for nx in GL.get(aL[-(n-1):], ()): stack.append((aL + (nx,), aR))
                        continue
                    if aR[-1] != 'E' and len(aR) < len(c.rp) + n - 1:
                        for nx in GR.get(aR[-(n-1):], ()): stack.append((aL, aR + (nx,)))
                        continue
                    r = self.apply(c, aL, aR)
                    if isinstance(r, str): return r
                for x, y in r:
                    grew |= addg(GL, x); grew |= addg(GR, y)
                    t = (x[:self.K], y[:self.K])
                    if t not in seen: seen.add(t); todo.append(t); self.parent[t] = ((tl, tr), (aL, aR), c.id if c is not None else -1)
            if grew: todo = list(seen)
        return ('closed', len(seen), sum(map(len, GL.values())), sum(map(len, GR.values())), len(self.tab.cases))

    def apply(self, hit, aL, aR):
        res, lctx, rctx = self.case_results(hit)
        tl = aL[len(hit.lp):]; tr = aR[len(hit.rp):]
        out = []
        for wl, wr in res:
            if lctx: Ls = self.seam(wl, tl, True) if wl else [tl]
            else: Ls = [wl + ('E',)]
            if rctx: Rs = self.seam(wr, tr, False) if wr else [tr]
            else: Rs = [wr + ('E',)]
            for x in Ls:
                for y in Rs:
                    if x is None or y is None: return 'seam ate E?'
                    out.append((x, y))
        return out

def fmt(c):
    from show import fmt_cfg
    return fmt_cfg(c.start) + '  ->  ' + fmt_cfg(c.fin)

if __name__ == '__main__':
    if sys.argv[1] == 'json':
        sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/py')
        import meet
        tab = meet.Table.load(); tab.T = 4
    else:
        tab = pickle.load(open(sys.argv[1], 'rb'))
    n = int(sys.argv[2]); upto = sys.argv[3]
    frames0 = set()
    if upto.endswith('.abs'):
        import itertools
        def conv(s):
            out = []
            for i in range(0, len(s), 2):
                k, c = s[i], s[i+1]
                out.append((k, int(c) if c.isdigit() else ('m', (ord(c) - 97) % MOD[k])))
            return tuple(out) + ('E',)
        for i, line in enumerate(open(upto)):
            if not line.startswith('A'): continue
            p = line.rstrip('\n').split(' ')
            if i % int(sys.argv[5]) == 0:
                frames0.add((conv(p[1]), conv(p[2])))
        upto = '/dev/null.txt'
    src = [] if upto == '/dev/null.txt' else open(upto) if upto.endswith('.txt') else subprocess.Popen(['/tmp/w/m3', upto, 'emit'], stdout=subprocess.PIPE, text=True).stdout
    for line in src:
        if not line.startswith('F'): continue
        step, j, (L, lend), (R, rend) = parse_frame(line)
        if j: continue
        frames0.add((absr(L[::-1]) + ('E',), absr(R) + ('E',)))
    print('initial abstract frames', len(frames0), flush=True)
    C = Closure(tab, n=n, W=14, K=int(sys.argv[4]) if len(sys.argv) > 4 else None)
    r = C.run(frames0, log=lambda *a, **k: print(*a, flush=True))
    print(r)
    if hasattr(C, 'fail'):
        t = (C.fail[0], C.fail[1]); print('FAIL frame', C.fail[2], '|', C.fail[3])
        for _ in range(25):
            if t not in C.parent: print('  (initial)', t); break
            p, ext, cid = C.parent[t]; print('  <- rule', cid, 'from', ext[0], '|', ext[1]); t = p
