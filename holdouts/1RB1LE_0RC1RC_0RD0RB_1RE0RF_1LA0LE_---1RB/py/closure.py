"""Abstract closure search (CPS over runs) for 1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB.

Abstract config: (L, q, R): L, R tuples of items in tape order; L[0]=='$' / R[-1]=='$' for the blank ends.
item: ('s', cells) literal | (w, c) run of word w in {'10','11','00'} with c an int (exact) or -m (meaning >= m, m>=0).
Beyond the window: n-gram sets (tape order) for left / right.

usage: SEED=1e9 ALLFAIL=1 MOD=3 python3 closure.py N RAD T MAXPROC   (the README run: 4 12 9 2500000, about 25 min)
"""
import os, sys, re, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import msim
from msim import M, Config, Rep, Lin, Blank
from bbtools.symtm import Ctx, TouchContext, NeedSplit, Halted, step as sstep, try_cross, try_rotate
from glue import ischeck_sym

WORDS = {'10': (1, 0), '11': (1, 1), '00': (0, 0)}
RX = re.compile(r'(?:10){3,}|(?:11){3,}|(?:00){3,}')

P = [3]
def ge(m): return ('ge', m)

class Fail(Exception): pass

# ---------- items <-> tokens
def to_tokens(items, varbase, env):
    out = []
    for i, it in enumerate(items):
        if it == '$': continue
        if it[0] == 's': out.extend(int(ch) for ch in it[1])
        else:
            w, c = it
            if isinstance(c, int): out.append(Rep(WORDS[w], Lin(c)))
            else:
                v = '%s%d' % (varbase, i); env[v] = i
                out.append(Rep(WORDS[w], P[0] * Lin(v) + c[1]))
    return out

def tok_items(toks):
    """symbolic tokens -> raw item list (literal strings / (w, int|ge))"""
    out = []
    for t in toks:
        if isinstance(t, int): out.append(('s', str(t)))
        elif isinstance(t, Rep):
            ws = ''.join(map(str, t.word))
            n = t.n
            if n.is_const():
                out.append(('s', ws * n.k)); continue
            if any(a % P[0] for a in n.c.values()): raise Fail('coef %r' % (t,))
            m = n.k
            if ws in WORDS: out.append((ws, ge(m)))
            elif len(ws) == 2 and ws[::-1] in WORDS:
                # (ab)^n = a (ba)^(n-1) b,  n >= 1
                if m < 1: raise NeedSplit(t)
                out += [('s', ws[0]), (ws[::-1], ge(m - 1)), ('s', ws[1])]
            elif len(ws) == 4 and ws[:2] == ws[2:] and ws[:2] in WORDS:
                out.append((ws[:2], ge(2 * m)))  # 2n copies, n = m + P v: 2m + P (2v)
            else: raise Fail('word %r' % (t,))
        else: raise Fail('tok %r' % (t,))
    return out

def canon(raw, T):
    """merge literals, extract runs, absorb copies, widen counts"""
    res = []
    def push(it):
        if it[0] == 's':
            if not it[1]: return
            if res and res[-1][0] == 's': res[-1] = ('s', res[-1][1] + it[1]); return
            res.append(it)
        else:
            w, c = it
            if res and res[-1][0] == w:
                c0 = res[-1][1]
                res[-1] = (w, ge(c0[1] + c[1]) if True else None); return
            res.append((w, c))
    for it in raw: push(it)
    # split literals into runs
    out = []
    for it in res:
        if it[0] == 's':
            s = it[1]; pos = 0
            for mm in RX.finditer(s):
                if mm.start() > pos: out.append(('s', s[pos:mm.start()]))
                x = mm.group(0); out.append((x[:2], len(x) // 2)); pos = mm.end()
            if pos < len(s): out.append(('s', s[pos:]))
        else: out.append(it)
    # merge runs of the same word, absorb literal copies next to symbolic runs
    ch = True
    while ch:
        ch = False
        for i in range(len(out) - 1):
            a, b = out[i], out[i + 1]
            if a[0] != 's' and a[0] == b[0]:
                out[i:i + 2] = [(a[0], addc(a[1], b[1]))]; ch = True; break
            if a[0] == 's' and b[0] == 's':
                out[i:i + 2] = [('s', a[1] + b[1])]; ch = True; break
            if a[0] == 's' and b[0] != 's' and a[1].endswith(b[0]):
                out[i:i + 2] = ([('s', a[1][:-2])] if len(a[1]) > 2 else []) + [(b[0], addc(b[1], 1))]; ch = True; break
            if b[0] == 's' and a[0] != 's' and b[1].startswith(a[0]):
                out[i:i + 2] = [(a[0], addc(a[1], 1))] + ([('s', b[1][2:])] if len(b[1]) > 2 else []); ch = True; break
        if not ch:
            # exact runs shorter than 3 back to literals
            for i, it in enumerate(out):
                if it[0] != 's' and isinstance(it[1], int) and it[1] < 3:
                    out[i] = ('s', it[0] * it[1]); ch = True
            out = [x for x in out if not (x[0] == 's' and x[1] == '')]
    # widen
    fin = []
    for it in out:
        if it[0] != 's':
            c = it[1]
            v = c if isinstance(c, int) else c[1]
            if v >= T + P[0] or (isinstance(c, int) and v >= T): c = ge(T + (v - T) % P[0])
            it = (it[0], c)
        fin.append(it)
    return fin

def addc(a, b):
    if isinstance(a, int) and isinstance(b, int): return a + b
    lo = lambda c: c if isinstance(c, int) else c[1]
    return ge(lo(a) + lo(b))

def show(it):
    if it == '$': return '$'
    if it[0] == 's': return it[1]
    c = it[1]
    return '(%s)^%s' % (it[0], c if isinstance(c, int) else '%d+' % c[1])

def show_cfg(L, q, R):
    return ' '.join(map(show, L)) + ' ' + 'ABCDEF'[q] + '> ' + ' '.join(map(show, R))

# ---------- symbolic run to the next checkpoint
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

class Search:
    bfs = True
    def __init__(self, n=3, rad=8, T=8):
        self.n, self.rad, self.T = n, rad, T
        self.seen = set(); self.queue = []
        self.grams = {'L': set(), 'R': set()}
        self.wait = {'L': {}, 'R': {}}   # key -> list of configs
        self.frozen = None; self.newgrams = []; self.strict = False
        self.fails = []; self.nproc = 0; self.parent = {}; self.cur = None

    def add(self, cfg):
        if cfg not in self.seen:
            self.seen.add(cfg); self.queue.append(cfg); self.parent[cfg] = self.cur

    def add_gram(self, side, g):
        if g in self.grams[side]: return
        if self.frozen is not None:
            self.newgrams.append((side, g, self.cur))
            if self.strict: raise Fail('new gram %s %s' % (side, ' | '.join(map(show, g))))
        self.grams[side].add(g)
        k = g[1:] if side == 'L' else g[:-1]
        for (L, q, R) in self.wait[side].get(k, []):
            if side == 'L': self.add(((g[0],) + L, q, R))
            else: self.add((L, q, R + (g[-1],)))

    def extend(self, cfg, side):
        L, q, R = cfg; n1 = self.n - 1
        if side == 'L':
            if L and L[0] == '$': raise Fail('touch $ L')
            k = L[:n1]
            if len(k) < n1: raise Fail('short L window')
            self.wait['L'].setdefault(k, []).append(cfg)
            for g in list(self.grams['L']):
                if g[1:] == k: self.add(((g[0],) + L, q, R))
        else:
            if R and R[-1] == '$': raise Fail('touch $ R')
            k = R[len(R) - n1:]
            if len(k) < n1: raise Fail('short R window')
            self.wait['R'].setdefault(k, []).append(cfg)
            for g in list(self.grams['R']):
                if g[:-1] == k: self.add((L, q, R + (g[-1],)))

    def process(self, cfg):
        L, q, R = cfg; n1 = self.n - 1
        env = {}
        lt = to_tokens(L, 'l', env); rt = to_tokens(R, 'r', env)
        left = ([Blank()] if L and L[0] == '$' else [Ctx('L')]) + lt
        right = rt + ([Blank()] if R and R[-1] == '$' else [Ctx('R')])
        c = Config(left, q, right)
        # frozen far parts
        fl = 0 if (L and L[0] == '$') else n1
        fr = 0 if (R and R[-1] == '$') else n1
        fl_t = to_tokens(L[:fl], 'l', {}); fr_t = to_tokens(R[len(R) - fr:], 'r', {}) if fr else []
        # names in fr_t must match: rebuild with correct indices
        fr_t = rt[len(rt) - len(to_tokens(R[len(R) - fr:], 'x', {})):] if fr else []
        try:
            e = symrun(c)
        except TouchContext as ex:
            a = ex.args[0]
            if isinstance(a, Ctx): self.extend(cfg, a.name); return
            raise Fail('touch %r' % (a,))
        except NeedSplit as ex:
            rep = ex.args[0]; vs = rep.n.vars()
            v = sorted(vs)[0]; side, idx = v[0], env[v]
            seq = list(L if side == 'l' else R); w, cc = seq[idx]; m = cc[1]
            for nv in (m, ge(m + P[0])):
                s2 = seq[:]; s2[idx] = (w, nv)
                self.add((tuple(s2), q, R) if side == 'l' else (L, q, tuple(s2)))
            return
        except Halted as ex:
            raise Fail('HALT %s' % ex)
        # check frozen parts untouched
        el = e.left; er = e.right
        startL = 1
        if fl:
            if el[1:1 + len(fl_t)] != lt[:len(fl_t)]: self.extend(cfg, 'L'); return
        if fr:
            if er[len(er) - 1 - len(fr_t):len(er) - 1] != fr_t: self.extend(cfg, 'R'); return
        try:
            iL = canon(tok_items(el[1:]), self.T); iR = canon(tok_items(er[:-1]), self.T)
        except NeedSplit as ex:
            raise Fail('split in output %r' % (ex.args[0],))
        if fl:
            if tuple(iL[:fl]) != L[:fl]: self.extend(cfg, 'L'); return
            iL = iL[fl:]
        if fr:
            if tuple(iR[len(iR) - fr:]) != R[len(R) - fr:]: self.extend(cfg, 'R'); return
            iR = iR[:len(iR) - fr]
        newL = (('$',) if fl == 0 else L[:fl]) + tuple(iL)
        newR = tuple(iR) + (('$',) if fr == 0 else R[len(R) - fr:])
        if fl == 0 and len(newL) > 1 and newL[1][0] == 's':
            s = newL[1][1].lstrip('0'); newL = ('$',) + ((('s', s),) if s else ()) + newL[2:]
        if fr == 0:
            # strip trailing zeros
            nr = list(newR[:-1])
            while nr and (nr[-1][0] == '00' or (nr[-1][0] == 's' and nr[-1][1].strip('0') == '')):
                nr.pop()
            if nr and nr[-1][0] == 's': nr[-1] = ('s', nr[-1][1].rstrip('0'))
            newR = tuple(nr) + ('$',)
        # truncate
        while len(newL) > self.rad and len(newL) >= self.n:
            self.add_gram('L', newL[:self.n]); newL = newL[1:]
        while len(newR) > self.rad and len(newR) >= self.n:
            self.add_gram('R', newR[-self.n:]); newR = newR[:-1]
        self.add((newL, e.state, newR))

    def run(self, maxproc=10**7, report=10000, stop_on_fail=True):
        t0 = time.time()
        while self.queue and self.nproc < maxproc:
            cfg = self.queue.pop(0) if self.bfs else self.queue.pop()
            self.nproc += 1; self.cur = cfg
            try:
                self.process(cfg)
            except Fail as ex:
                self.fails.append((cfg, str(ex)))
                if stop_on_fail: return False
            if self.nproc % report == 0:
                print('proc %d seen %d queue %d grams %d/%d  %.0fs' % (self.nproc, len(self.seen), len(self.queue),
                      len(self.grams['L']), len(self.grams['R']), time.time() - t0), flush=True)
        return not self.queue and not self.fails

def real_items(its, T):
    raw = [('s', x) if isinstance(x, str) else (x[0], x[1]) for x in its]
    return canon(raw, T)

def seed_from_run(S, N, every=1):
    """add the run's checkpoint configs (windows) and the n-grams of its tapes"""
    from msim import Sim, jump, norm
    s = Sim(); k = 0; gl = set(); gr = set()
    while s.steps < N:
        c = s.c
        if ischeck_sym(c):
            if jump(s): continue
            k += 1
            li, ri = norm(s.c)
            L = ('$',) + tuple(real_items(li, S.T)); R = tuple(real_items(ri, S.T)) + ('$',)
            for i in range(len(L) - S.n + 1): gl.add(L[i:i + S.n])
            for i in range(len(R) - S.n + 1): gr.add(R[i:i + S.n])
            if k % every == 0:
                S.add((L[max(0, len(L) - S.rad):], s.c.state, R[:S.rad]))
        s.move()
    return gl, gr

def stats(S):
    from collections import Counter
    lit = Counter(); 
    for (L, q, R) in S.seen:
        for it in L + R:
            if it != '$' and it[0] == 's': lit[len(it[1])] += 1
    print('literal lengths', sorted(lit.items())[-10:])
    items = set(it for (L, q, R) in S.seen for it in L + R)
    print('distinct items', len(items))

if __name__ == '__main__':
    n, rad, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    P[0] = int(os.environ.get('MOD', '3'))
    S = Search(n, rad, T)
    S.add((('$',), 0, ('$',)))
    if os.environ.get('SEED'):
        gl, gr = seed_from_run(S, float(os.environ['SEED']), int(os.environ.get('EVERY', '1')))
        S.grams['L'] |= gl; S.grams['R'] |= gr; S.frozen = True
        S.strict = bool(os.environ.get('STRICT'))
        print('seeded: configs %d grams %d/%d' % (len(S.queue), len(gl), len(gr)), flush=True)
    ok = S.run(maxproc=int(float(sys.argv[4])) if len(sys.argv) > 4 else 10**7, stop_on_fail=not os.environ.get('ALLFAIL'))
    if os.environ.get('ALLFAIL'):
        from collections import Counter
        cnt = Counter(); ex = {}
        for cfg, msg in S.fails:
            L, q, R = cfg; k = (msg, show_cfg(L[-3:], q, R[:3]))
            cnt[k] += 1; ex.setdefault(k, cfg)
        print('distinct fail patterns', len(cnt))
        for k, v in cnt.most_common(40): print(v, k[0], '::', k[1], '   e.g.', show_cfg(*ex[k])[:300])
        import pickle; pickle.dump((S.fails[:2000], {c: S.parent.get(c) for c, _ in S.fails[:200]}), open('fails.pkl', 'wb'))
    stats(S)
    print('new grams', len(S.newgrams))
    for side, g, par in S.newgrams[:10]:
        print('NEWGRAM', side, ' | '.join(map(show, g)), '   from', show_cfg(*par) if par else None)
    print('closed' if ok else 'not closed', 'proc', S.nproc, 'seen', len(S.seen), 'grams', len(S.grams['L']), len(S.grams['R']))
    for cfg, msg in S.fails[:5]:
        print('FAIL', msg, '::', show_cfg(*cfg))
        ch = []; c = cfg
        while c is not None and len(ch) < 100000: ch.append(c); c = S.parent.get(c)
        import pickle; pickle.dump(ch, open(os.environ.get('CHAIN','chain.pkl'),'wb'))
        for c in reversed(ch[:60]): print('   ', show_cfg(*c))
