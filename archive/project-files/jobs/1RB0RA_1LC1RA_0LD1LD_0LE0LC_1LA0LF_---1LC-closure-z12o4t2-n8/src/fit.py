"""E0-event case table for 1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC."""
import sys, subprocess, pickle, collections
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from bbtools import symtm
from bbtools.symtm import Config, Rep, Ctx, Blank, Lin
from bbtools.machine import Machine
M = "1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC"
m = Machine.parse(M)
BIT = {'Z': 0, 'O': 1}

def canon(runs):
    """canonical run list (LtoR) of a finite stretch of tape."""
    toks = []  # ('s',b) single, ('b',b,n) barrier, ('t',n) T block (n>=3)
    for k, n in runs:
        if n <= 0: continue
        if k == 'T':
            if n <= 2: toks += [('s', 1), ('s', 0)] * n
            else: toks.append(('t', n))
        else:
            b = BIT[k]
            if n <= 2: toks += [('s', b)] * n
            else: toks += [('s', b), ('b', b, n - 2), ('s', b)]
    out = []
    reg = []
    def first(t): return 1 if t[0] == 't' else t[1]
    def last(t): return 0 if t[0] == 't' else t[1]
    def flush():
        if not reg: return
        nb = sum(1 if t[0] == 's' else 2 * t[1] for t in reg)
        f, l = first(reg[0]), last(reg[-1])
        s = 0 if f == 1 else 1
        e = nb if l == 0 else nb - 1
        k = (e - s) // 2
        if k >= 2:
            if s: out.append(('s', 0))
            out.append(('t', k))
            if l == 1: out.append(('s', 1))
        else:
            for t in reg:
                if t[0] == 's': out.append(t)
                else: out.extend([('s', 1), ('s', 0)] * t[1])
        reg.clear()
    for t in toks:
        if t[0] == 'b':
            flush(); out.append(t); continue
        if reg and last(reg[-1]) == first(t):
            flush()
        reg.append(t)
    flush()
    res = []
    for t in out:
        if t[0] == 't': res.append(['T', t[1]]); continue
        k = 'O' if t[1] == 1 else 'Z'
        n = 1 if t[0] == 's' else t[2]
        if res and res[-1][0] == k: res[-1][1] += n
        else: res.append([k, n])
    return [tuple(r) for r in res]

def parse_frame(line):
    # F step j L (|/...) runs R runs (|/...)
    p = line.split()
    step, j = int(p[1]), int(p[2])
    i = p.index('L'); r = p.index('R')
    lend = p[i + 1] == '|'
    L = [(t[0], int(t[1:])) for t in p[i + 2:r]]
    R = [(t[0], int(t[1:])) for t in p[r + 1:-1]]
    rend = p[-1] == '|'
    # head cell = last cell of L (facing left), 0 if L empty
    if L:
        k, n = L[-1]
        if k == 'T':
            L = L[:-1] + ([('T', n - 1)] if n > 1 else []) + [('O', 1)]; hb = 0
        else:
            hb = BIT[k]; L = L[:-1] + ([(k, n - 1)] if n > 1 else [])
    else:
        hb = 0
    R = [('O' if hb else 'Z', 1)] + R
    L = canon(L); R = canon(R)
    if lend:
        while L and L[0][0] == 'Z': L = L[1:]
    if rend:
        while R and R[-1][0] == 'Z' and len(R) > 1: R = R[:-1]
    return step, j, (L, lend), (R, rend)

WORD = {'Z': (0,), 'O': (1,), 'T': (1, 0)}

class Case:
    pass

def run_tokens(kind, n, par, name, side):
    """symtm tokens for a run: literal if name is None, else (word*par)^(name + n//par) plus n%par literal copies."""
    w = WORD[kind]
    if name is None:
        return list(w) * n
    rep = Rep(w * par, Lin(name) + n // par)
    lit = list(w) * (n % par)
    return ([rep] + lit) if side == 'L' else (lit + [rep])

def make_pattern(L, lend, R, rend, wl, wr, T, parT, extra):
    """extra[(side,i)] = additional literal cells (multiple of par) or 'lit'."""
    lp, rp = [], []
    ltoks = []; rtoks = []
    lw = L[len(L) - wl:] if wl else []
    vmap = {}
    def one(side, i, k, n, pl, toks):
        par = parT if k == 'T' else 2
        e = extra.get((side, i), 0)
        if n < T or e == 'lit' or n < T + e:
            pl.append((k, 'lit', n)); toks += run_tokens(k, n, 0, None, side); return
        base = T + e + (n - T - e) % par
        v = f"v{len(vmap)}"; vmap[v] = (side, i)
        pl.append((k, 'var', base, par, v)); toks += run_tokens(k, base, par, v, side)
    for i, (k, n) in enumerate(lw):
        one('L', wl - 1 - i, k, n, lp, ltoks)   # index counted from the head
    for i, (k, n) in enumerate(R[:wr]):
        one('R', i, k, n, rp, rtoks)
    le = lend and wl == len(L); re_ = rend and wr == len(R)
    left = [Blank() if le else Ctx('L')] + ltoks
    right = rtoks + [Blank() if re_ else Ctx('R')]
    return lp, rp, le, re_, Config(left, 0, right), vmap

def is_e0(before):
    if before.state != 4: return False
    c = before.copy()
    return symtm._unroll_front(c.right) == 0

def symrun(cfg):
    trace = []
    def stop(c):
        if not trace: return False
        t = trace[-1]
        return t[0] == 'step' and is_e0(t[1])
    fin = symtm.run(m, cfg.copy(), stop, max_moves=3000, trace=trace, rotate=True)
    # E0 inside a cross?
    for t in trace:
        if t[0] == 'cross' and 4 in cross_states(t[3]):
            raise ValueError('E inside cross')
    return fin, trace

def cross_states(x):
    # simulate one copy of the cross concretely to see the states used
    from bbtools.symtm import _one_copy_right
    c = Config([Ctx('L')] + list(x.u if x.d == 'r' else x.w), 0, list(x.w if x.d == 'r' else x.u) + [Ctx('R')])
    return set()  # filled below

def match(case, L, lend, R, rend):
    if len(L) < len(case.lp) or len(R) < len(case.rp): return None
    if case.le and len(L) != len(case.lp): return None
    if case.re and len(R) != len(case.rp): return None
    vals = {}
    for p, (k, n) in zip(case.lp, L[len(L) - len(case.lp):] if case.lp else []):
        if p[0] != k: return None
        if p[1] == 'lit':
            if n != p[2]: return None
        else:
            if n < p[2] or (n - p[2]) % p[3]: return None
            vals[p[4]] = (n - p[2]) // p[3]
    for p, (k, n) in zip(case.rp, R):
        if p[0] != k: return None
        if p[1] == 'lit':
            if n != p[2]: return None
        else:
            if n < p[2] or (n - p[2]) % p[3]: return None
            vals[p[4]] = (n - p[2]) // p[3]
    return vals

def build_case(L, lend, R, rend, T=4, parT=1):
    wl, wr = min(1, len(L)), min(2, len(R))
    extra = {}
    for _ in range(80):
        lp, rp, le, re_, cfg, vmap = make_pattern(L, lend, R, rend, wl, wr, T, parT, extra)
        try:
            fin, trace = symrun(cfg)
        except symtm.TouchContext as e:
            s = str(e)
            if s == 'L' and wl < len(L): wl += 1; continue
            if s == 'R' and wr < len(R): wr += 1; continue
            return None, f'touch {s}'
        except symtm.NeedSplit as e:
            vs = e.args[0].n.vars()
            if not vs: return None, f'split {e}'
            for v in vs:
                key = vmap[v]
                par = 2 if parT == 2 or (key[0] == 'L' and L[len(L)-1-key[1]][0] != 'T') or (key[0] == 'R' and R[key[1]][0] != 'T') else 1
                old = extra.get(key, 0)
                extra[key] = 'lit' if old == 'lit' or old >= 24 else old + par
            continue
        except symtm.Halted as e:
            return None, f'HALT {e}'
        except (ValueError, RuntimeError) as e:
            return None, str(e)
        c = Case(); c.lp, c.rp, c.le, c.re, c.start, c.fin = lp, rp, le, re_, cfg, fin
        c.ntrace = len(trace)
        return c, None
    return None, 'window'

class Table:
    def __init__(self, T=4):
        self.cases = []; self.idx = collections.defaultdict(list); self.T = T
        self.fails = collections.Counter(); self.failex = {}
    def key(self, L, R):
        return (L[-1][0] if L else '-', R[0][0], R[0][1] if R[0][1] < 3 else 9)
    def find(self, L, lend, R, rend):
        for c in self.idx[self.key(L, R)]:
            v = match(c, L, lend, R, rend)
            if v is not None: return c, v
        return None, None
    def feed(self, line):
        step, j, (L, lend), (R, rend) = parse_frame(line)
        if j: return 'jump'
        c, v = self.find(L, lend, R, rend)
        if c is not None:
            c.hits += 1; return 'hit'
        c, err = build_case(L, lend, R, rend, self.T)
        if c is None:
            self.fails[err.split(':')[0][:40]] += 1; self.failex.setdefault(err[:40], (step, L[-6:], R[:8], err)); return 'fail'
        if match(c, L, lend, R, rend) is None:
            self.fails['nomatch'] += 1; self.failex.setdefault('nomatch', (step, L, R)); return 'fail'
        c.hits = 1; c.first = step; c.id = len(self.cases)
        self.cases.append(c); self.idx[self.key(L, R)].append(c)
        return 'new'

if __name__ == '__main__':
    import time
    upto = sys.argv[1]; T = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    tab = Table(T)
    p = subprocess.Popen(['/tmp/w/m3', upto, 'emit'], stdout=subprocess.PIPE, text=True)
    cnt = collections.Counter(); t0 = time.time(); lastnew = 0
    for line in p.stdout:
        if not line.startswith('F'): continue
        r = tab.feed(line); cnt[r] += 1
        if r == 'new': lastnew = int(line.split()[1])
        if sum(cnt.values()) % 20000 == 0:
            print(dict(cnt), len(tab.cases), 'last new at', lastnew, f'{time.time()-t0:.0f}s', flush=True)
    print('FINAL', dict(cnt), len(tab.cases), 'last new at', lastnew)
    print(tab.fails.most_common(10))
    for k, v in list(tab.failex.items())[:10]: print(k, str(v)[:400])
    pickle.dump(tab, open(f'/tmp/w/tab_{upto}_{T}.pkl', 'wb'))
