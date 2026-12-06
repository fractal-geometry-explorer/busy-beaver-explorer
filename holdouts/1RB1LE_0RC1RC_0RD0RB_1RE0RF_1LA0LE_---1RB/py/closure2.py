"""Relational closure search for 1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB.

Like closure.py, but the large counts in the window keep their order: an abstract config carries a chain
x_0 <= x_1 <= ... of its large counts (each >= T), with each gap either exact (< T) or large (>= T), and every count's
residue mod P.  Items: ('s', cells) | (w, int) exact small | (w, ('R', i)) the i-th smallest large count | '$'.
Beyond the window: n-grams of independent items (w, int) | (w, ('ge', m)).

usage: SEED=1e9 ALLFAIL=1 CORE=3 python3 closure2.py N RAD MAXPROC   (the README run: 4 12 2500000, about 28 min, 6 GB)
"""
import os, sys, re, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import msim
from msim import M, Config, Rep, Lin, Blank
from bbtools.symtm import Ctx, TouchContext, NeedSplit, Halted, step as sstep, try_cross, try_rotate
from glue import ischeck_sym

WORDS = {'10': (1, 0), '11': (1, 1), '00': (0, 0)}
RX = re.compile(r'(?:10){3,}|(?:11){3,}|(?:00){3,}')
T = 9; P = 3

class Fail(Exception): pass

def symrun(cfg, maxm=200000):
    first = True
    for _ in range(maxm):
        if not first and ischeck_sym(cfg): return cfg
        first = False
        x = try_cross(M, cfg)
        if x is None:
            c2 = cfg.copy(); rot = try_rotate(c2)
            if rot is not None:
                x = try_cross(M, c2)
                if x is not None:
                    cfg.left, cfg.right = c2.left, c2.right; continue
            sstep(M, cfg)
    raise Fail('long')

def base(r):  # smallest value >= T that is = r mod P
    return T + ((r - T) % P)

# ---------- forms
def chain_forms(chain):
    """chain: tuple of (r, gap) with gap None for the first, int exact, or 'B'. -> list of Lin"""
    out = []; x = None
    for i, (r, g) in enumerate(chain):
        if i == 0: x = Lin(base(r)) + P * Lin('v0')
        elif g == 'B': x = x + base(r - chain[i - 1][0]) + P * Lin('v%d' % i)
        else: x = x + g
        out.append(x)
    return out

def items_forms(items, forms, tag):
    out = []
    for i, it in enumerate(items):
        if it == '$' or it[0] == 's': out.append(it)
        else:
            w, c = it
            if isinstance(c, int): out.append((w, Lin(c)))
            elif c[0] == 'ge': out.append((w, Lin(c[1]) + P * Lin('g%s%d' % (tag, i))))
            else: out.append((w, forms[c[1]]))
    return out

def to_tokens(fitems):
    out = []
    for it in fitems:
        if it == '$': continue
        if it[0] == 's': out.extend(int(ch) for ch in it[1])
        else: out.append(Rep(WORDS[it[0]], it[1]))
    return out

def tok_items(toks):
    out = []
    for t in toks:
        if isinstance(t, int): out.append(('s', str(t)))
        elif isinstance(t, Rep):
            ws = ''.join(map(str, t.word)); n = t.n
            if n.is_const(): out.append(('s', ws * n.k)); continue
            if any(a % P or a < 0 for a in n.c.values()): raise Fail('coef %r' % (t,))
            if ws in WORDS: out.append((ws, n))
            elif len(ws) == 2 and ws[::-1] in WORDS:
                if n.k < 1: raise NeedSplit(t)
                out += [('s', ws[0]), (ws[::-1], n - 1), ('s', ws[1])]
            elif len(ws) == 4 and ws[:2] == ws[2:] and ws[:2] in WORDS:
                out.append((ws[:2], 2 * n))
            else: raise Fail('word %r' % (t,))
        else: raise Fail('tok %r' % (t,))
    return out

def canon(raw):
    """items with Lin counts -> merged/normalised (counts Lin)"""
    res = []
    for it in raw:
        if it[0] == 's':
            if not it[1]: continue
            if res and res[-1][0] == 's': res[-1] = ('s', res[-1][1] + it[1]); continue
            res.append(it)
        else: res.append(it)
    out = []
    for it in res:
        if it[0] == 's':
            s = it[1]; pos = 0
            for mm in RX.finditer(s):
                if mm.start() > pos: out.append(('s', s[pos:mm.start()]))
                x = mm.group(0); out.append((x[:2], Lin(len(x) // 2))); pos = mm.end()
            if pos < len(s): out.append(('s', s[pos:]))
        else: out.append(it)
    ch = True
    while ch:
        ch = False
        for i in range(len(out) - 1):
            a, b = out[i], out[i + 1]
            if a[0] != 's' and a[0] == b[0]:
                out[i:i + 2] = [(a[0], a[1] + b[1])]; ch = True; break
            if a[0] == 's' and b[0] == 's':
                out[i:i + 2] = [('s', a[1] + b[1])]; ch = True; break
            if a[0] == 's' and b[0] != 's' and a[1].endswith(b[0]):
                out[i:i + 2] = ([('s', a[1][:-2])] if len(a[1]) > 2 else []) + [(b[0], b[1] + 1)]; ch = True; break
            if b[0] == 's' and a[0] != 's' and b[1].startswith(a[0]):
                out[i:i + 2] = [(a[0], a[1] + 1)] + ([('s', b[1][2:])] if len(b[1]) > 2 else []); ch = True; break
        if not ch:
            for i, it in enumerate(out):
                if it[0] != 's' and it[1].is_const() and it[1].k < 3:
                    out[i] = ('s', it[0] * it[1].k); ch = True
            out = [x for x in out if not (x[0] == 's' and x[1] == '')]
    return out

def proj(it):
    """independent view of a form item (for n-grams)"""
    if it == '$' or it[0] == 's': return it
    w, f = it
    if f.is_const(): return (w, f.k) if f.k < T else (w, ('ge', base(f.k)))
    return (w, ('ge', f.k if f.k < T else base(f.k)))

def sign(f):
    """('eq', c) | ('ge', c) | ('le', c) | ('?', c)"""
    cs = list(f.c.values())
    if not cs: return ('eq', f.k)
    if all(a >= 0 for a in cs): return ('ge', f.k)
    if all(a <= 0 for a in cs): return ('le', f.k)
    return ('?', f.k)

def gap_opts(d):
    s, c = sign(d); r = c % P
    if s == 'eq': return [] if c < 0 else ([c] if c < T else ['B'])
    if s == 'ge': lo, hi, big = max(c, 0), T - 1, True
    elif s == 'le': lo, hi, big = 0, min(c, T - 1), c >= T
    else: lo, hi, big = 0, T - 1, True
    ex = [v for v in range(lo, hi + 1) if v % P == r and (s != 'ge' or v >= c)]
    return ex + (['B'] if big else [])

def topo_orders(n, le):
    """all orders of range(n) consistent with le[a][b] (a must come before b)"""
    res = []
    def rec(order, left):
        if not left:
            res.append(tuple(order))
            if len(res) > 5000: raise Fail('order blowup')
            return
        for x in sorted(left):
            if any(le[y][x] for y in left if y != x): continue
            rec(order + [x], left - {x})
    rec([], frozenset(range(n)))
    return res

MAXB = [20000]
CORE = [5]
def reabs(Lf, q, Rf):
    """form items -> set of abstract configs"""
    K = CORE[0]
    Lf = [proj(it) if (j < len(Lf) - K and it != '$' and it[0] != 's') else it for j, it in enumerate(Lf)]
    Rf = [proj(it) if (j >= K and it != '$' and it[0] != 's') else it for j, it in enumerate(Rf)]
    allit = list(Lf) + list(Rf)
    idx = [i for i, it in enumerate(allit) if it != '$' and it[0] != 's' and isinstance(it[1], Lin)]
    opts = []
    for i in idx:
        f = allit[i][1]
        if f.is_const(): opts.append([f.k] if f.k < T else ['B'])
        else:
            ex = [f.k + P * n for n in range(T) if f.k + P * n < T]
            opts.append(ex + ['B'])
    out = set()
    count = 0
    ncho = 1
    for o in opts: ncho *= len(o)
    if ncho > 4096: raise Fail('reabs choices %d' % ncho)
    for choice in itertools.product(*opts):
        big = [i for i, c in zip(idx, choice) if c == 'B']
        forms = [allit[i][1] for i in big]
        nb = len(big)
        le = [[False] * nb for _ in range(nb)]
        for a in range(nb):
            for b in range(nb):
                if a != b:
                    s, c = sign(forms[b] - forms[a])
                    if s in ('eq', 'ge') and c >= 0 and not (s == 'eq' and c == 0 and b < a): le[a][b] = True
        for order in topo_orders(nb, le):
            count += 1
            if count > MAXB[0]: raise Fail('reabs blowup (orders)')
            gl = []
            ok = True
            for j in range(1, nb):
                g = gap_opts(forms[order[j]] - forms[order[j - 1]])
                if not g: ok = False; break
                gl.append(g)
            if not ok: continue
            for gaps in itertools.product(*gl):
                count += 1
                if count > MAXB[0]: raise Fail('reabs blowup')
                chain = tuple((forms[order[j]].k % P, None if j == 0 else gaps[j - 1]) for j in range(nb))
                rank = {big[order[j]]: j for j in range(nb)}
                new = list(allit)
                for i, c in zip(idx, choice):
                    w = allit[i][0]
                    new[i] = (w, ('R', rank[i])) if c == 'B' else (w, c)
                out.add((tuple(new[:len(Lf)]), q, tuple(new[len(Lf):]), chain))
    return out

def show(it, chain=None):
    if it == '$': return '$'
    if it[0] == 's': return it[1]
    c = it[1]
    if isinstance(c, int): return '(%s)^%d' % (it[0], c)
    if c[0] == 'ge': return '(%s)^%d+' % (it[0], c[1])
    return '(%s)^x%d' % (it[0], c[1])

def show_chain(chain):
    s = []
    for i, (r, g) in enumerate(chain):
        if i == 0: s.append('x0>=%d' % base(r))
        else: s.append(('+%d' % g) if g != 'B' else ('+%d+' % base(r - chain[i - 1][0])))
    return ' '.join(s)

def show_cfg(cfg):
    L, q, R, ch = cfg
    return ' '.join(map(show, L)) + ' ' + 'ABCDEF'[q] + '> ' + ' '.join(map(show, R)) + '   [' + show_chain(ch) + ']'

class Search:
    def __init__(self, n=4, rad=12):
        self.n, self.rad = n, rad
        self.seen = set(); self.queue = []
        self.grams = {'L': set(), 'R': set()}
        self.wait = {'L': {}, 'R': {}}
        self.fails = []; self.nproc = 0; self.parent = {}; self.cur = None
        self.newgrams = 0

    def add(self, cfg):
        if cfg not in self.seen:
            self.seen.add(cfg); self.queue.append(cfg); self.parent[cfg] = self.cur

    def add_gram(self, side, g):
        if g in self.grams[side]: return
        self.grams[side].add(g); self.newgrams += 1
        k = g[1:] if side == 'L' else g[:-1]
        for cfg in self.wait[side].get(k, []):
            self.queue.append(cfg)    # reprocess

    def key(self, fitems, side):
        n1 = self.n - 1
        if side == 'L':
            if fitems and fitems[0] == '$': return None
            return tuple(proj(x) for x in fitems[:n1])
        if fitems and fitems[-1] == '$': return None
        return tuple(proj(x) for x in fitems[len(fitems) - n1:])

    def process(self, cfg):
        L, q, R, chain = cfg
        forms = chain_forms(chain)
        work = [(items_forms(L, forms, 'l'), items_forms(R, forms, 'r'))]
        n1 = self.n - 1
        steps = 0; t0 = time.time()
        while work:
            steps += 1
            if time.time() - t0 > 20: raise Fail('slow %d branches, window %d+%d' % (len(work), len(Lf), len(Rf)))
            if steps > 5000: raise Fail('too many branches')
            Lf, Rf = work.pop()
            left = ([Blank()] if Lf and Lf[0] == '$' else [Ctx('L')]) + to_tokens(Lf)
            right = to_tokens(Rf) + ([Blank()] if Rf and Rf[-1] == '$' else [Ctx('R')])
            c = Config(left, q, right)
            fl = 0 if (Lf and Lf[0] == '$') else n1
            fr = 0 if (Rf and Rf[-1] == '$') else n1
            try:
                e = symrun(c)
                el, er = e.left, e.right
                iL = canon(tok_items(el[1:])); iR = canon(tok_items(er[:-1]))
            except TouchContext as ex:
                a = ex.args[0]
                if not isinstance(a, Ctx): raise Fail('touch %r' % (a,))
                self.extend(cfg, Lf, Rf, a.name, work); continue
            except NeedSplit as ex:
                rep = ex.args[0]; vs = sorted(rep.n.vars(), key=lambda v: (v[0] != 'v', v))
                if not vs: raise Fail('split const')
                v = vs[0]
                for sub in (Lin(0), Lin(v) + 1):
                    work.append((subst(Lf, v, sub), subst(Rf, v, sub)))
                continue
            except Halted as ex:
                raise Fail('HALT %s' % ex)
            if fl:
                if not same_items(iL[:fl], Lf[:fl]): self.extend(cfg, Lf, Rf, 'L', work); continue
                iL = iL[fl:]
            if fr:
                if not same_items(iR[len(iR) - fr:], Rf[len(Rf) - fr:]): self.extend(cfg, Lf, Rf, 'R', work); continue
                iR = iR[:len(iR) - fr]
            newL = (['$'] if fl == 0 else list(Lf[:fl])) + iL
            newR = iR + (['$'] if fr == 0 else list(Rf[len(Rf) - fr:]))
            if fl == 0 and len(newL) > 1 and newL[1][0] == 's':
                s = newL[1][1].lstrip('0'); newL = ['$'] + ([('s', s)] if s else []) + newL[2:]
            if fr == 0:
                nr = newR[:-1]
                while nr and (nr[-1][0] == '00' or (nr[-1][0] == 's' and nr[-1][1].strip('0') == '')): nr.pop()
                if nr and nr[-1][0] == 's': nr[-1] = ('s', nr[-1][1].rstrip('0'))
                newR = nr + ['$']
            while len(newL) > self.rad and len(newL) >= self.n:
                self.add_gram('L', tuple(proj(x) for x in newL[:self.n])); newL = newL[1:]
            while len(newR) > self.rad and len(newR) >= self.n:
                self.add_gram('R', tuple(proj(x) for x in newR[-self.n:])); newR = newR[:-1]
            for nc in reabs(newL, e.state, newR):
                self.add(nc)

    def extend(self, cfg, Lf, Rf, side, work):
        k = self.key(Lf if side == 'L' else Rf, side)
        if k is None: raise Fail('touch $ ' + side)
        if len(k) < self.n - 1: raise Fail('short window ' + side)
        lst = self.wait[side].setdefault(k, [])
        if not lst or lst[-1] is not cfg: lst.append(cfg)
        cnt = [0]
        def fresh(it):
            if it == '$' or it[0] == 's': return it
            w, c = it
            if isinstance(c, int): return (w, Lin(c))
            cnt[0] += 1
            return (w, Lin(c[1]) + P * Lin('u%d' % cnt[0]))
        for g in list(self.grams[side]):
            if side == 'L' and g[1:] == k:
                for nc in reabs([fresh(g[0])] + list(Lf), cfg[1], Rf): self.add(nc)
            elif side == 'R' and g[:-1] == k:
                for nc in reabs(Lf, cfg[1], list(Rf) + [fresh(g[-1])]): self.add(nc)

    def run(self, maxproc=10**7, report=10000, stop_on_fail=True):
        t0 = time.time()
        while self.queue and self.nproc < maxproc:
            cfg = self.queue.pop(0)
            self.nproc += 1; self.cur = cfg
            tp = time.time()
            try:
                self.process(cfg)
            except Fail as ex:
                self.fails.append((cfg, str(ex)))
                print('FAIL', ex, '::', show_cfg(cfg)[:400], flush=True)
                if stop_on_fail: return False
            if time.time() - tp > 5: print('slow config %.1fs: %s' % (time.time() - tp, show_cfg(cfg)[:300]), flush=True)
            if self.nproc % report == 0:
                print('proc %d seen %d queue %d grams %d/%d  %.0fs' % (self.nproc, len(self.seen), len(self.queue),
                      len(self.grams['L']), len(self.grams['R']), time.time() - t0), flush=True)
        return not self.queue and not self.fails

def subst(F, v, sub):
    out = []
    for it in F:
        if it == '$' or it[0] == 's': out.append(it); continue
        w, f = it
        a = f.c.get(v, 0)
        if a:
            c = dict(f.c); del c[v]
            f = Lin(f.k, c) + a * sub
        out.append((w, f))
    return out

def same_items(a, b):
    if len(a) != len(b): return False
    for x, y in zip(a, b):
        if x == '$' or y == '$' or x[0] == 's' or y[0] == 's':
            if x != y: return False
        elif x[0] != y[0] or not (x[1] == y[1]): return False
    return True

def seed_from_run(S, N, every=1):
    from msim import Sim, jump, norm
    s = Sim(); k = 0
    while s.steps < N:
        c = s.c
        if ischeck_sym(c):
            if jump(s): continue
            k += 1
            li, ri = norm(s.c)
            Lf = ['$'] + canon([('s', x) if isinstance(x, str) else (x[0], Lin(x[1])) for x in li])
            Rf = canon([('s', x) if isinstance(x, str) else (x[0], Lin(x[1])) for x in ri]) + ['$']
            for i in range(len(Lf) - S.n + 1): S.grams['L'].add(tuple(proj(x) for x in Lf[i:i + S.n]))
            for i in range(len(Rf) - S.n + 1): S.grams['R'].add(tuple(proj(x) for x in Rf[i:i + S.n]))
            if k % every == 0:
                for nc in reabs(Lf[max(0, len(Lf) - S.rad):], s.c.state, Rf[:S.rad]): S.add(nc)
        s.move()

if __name__ == '__main__':
    import faulthandler, signal, gc; faulthandler.register(signal.SIGUSR1); gc.disable()
    n, rad = int(sys.argv[1]), int(sys.argv[2])
    T = int(os.environ.get('T', '9')); P = int(os.environ.get('MOD', '3')); CORE[0] = int(os.environ.get('CORE', '5'))
    S = Search(n, rad)
    S.add(((('$',)), 0, ('$',), ()))
    if os.environ.get('SEED'):
        seed_from_run(S, float(os.environ['SEED']), int(os.environ.get('EVERY', '1')))
        print('seeded: configs %d grams %d/%d' % (len(S.queue), len(S.grams['L']), len(S.grams['R'])), flush=True)
    ok = S.run(maxproc=int(float(sys.argv[3])), stop_on_fail=not os.environ.get('ALLFAIL'))
    from collections import Counter
    cl = Counter(len(c[3]) for c in S.seen); print('chain lengths', sorted(cl.items()))
    wl = Counter((len(c[0]), len(c[2])) for c in S.seen); print('window sizes', wl.most_common(10))
    hd = Counter(' '.join(map(show, c[0][-2:])) + ' ' + 'ABCDEF'[c[1]] + '> ' + ' '.join(map(show, c[2][:2])) for c in S.seen)
    print('head contexts', len(hd)); [print('  ', v, k) for k, v in hd.most_common(25)]
    import random; smp = random.Random(1).sample(sorted(S.seen, key=str), 30)
    for c in smp: print('  sample', show_cfg(c)[:400])
    print('closed' if ok else 'not closed', 'proc', S.nproc, 'seen', len(S.seen), 'grams', len(S.grams['L']), len(S.grams['R']), 'new grams', S.newgrams)
    from collections import Counter
    cnt = Counter(); ex = {}
    for cfg, msg in S.fails:
        L, q, R, ch = cfg; k = (msg, ' '.join(map(show, L[-3:])) + ' ' + 'ABCDEF'[q] + '> ' + ' '.join(map(show, R[:3])))
        cnt[k] += 1; ex.setdefault(k, cfg)
    for k, v in cnt.most_common(30): print(v, k[0], '::', k[1], '   e.g.', show_cfg(ex[k])[:400])
    if S.fails:
        c = S.fails[0][0]; ch = []
        while c is not None and len(ch) < 200: ch.append(c); c = S.parent.get(c)
        for c in reversed(ch[:50]): print('   ', show_cfg(c)[:400])
