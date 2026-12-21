"""Abstract (region-level) symbolic exploration of T25: does a closed set of shapes exist?"""
import sys, itertools, collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from dataclasses import dataclass
from bbtools import symtm
from bbtools.symtm import Config, Rep, Ctx, Blank, Lin, lin, canon, TouchContext, NeedSplit, Halted, tokens, run
from bbtools.machine import Machine, STATES
def _safe_step(m, cfg):
    sym = symtm._unroll_front(cfg.right)
    tr = m.table[cfg.state][sym]
    if tr is None:
        raise Halted(f"{STATES[cfg.state]}{sym}")
    w, d, s = tr
    if d != 1:
        symtm._unroll_back(cfg.left)
    cfg.right[0] = w
    if d == 1:
        cfg.left.append(cfg.right.pop(0))
    else:
        cfg.right.insert(0, cfg.left.pop())
    cfg.state = s
    cfg.steps = cfg.steps + 1
symtm.step = _safe_step
M = Machine.parse("1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC")

@dataclass(frozen=True)
class Region(Ctx):
    tmpl: tuple = ()
    lo: int = 1
    def __repr__(self): return '[' + ' '.join(map(str, self.tmpl)) + ']*' + ('>=%d' % self.lo if self.lo > 1 else '')

_fresh = itertools.count()
def fresh(p='v'): return f'{p}{next(_fresh)}'

def subst_lin(l, v, e):
    if v not in l.c: return l
    a = l.c[v]; c = {x: y for x, y in l.c.items() if x != v}
    return Lin(l.k, c) + a * lin(e)
def subst_tok(t, v, e):
    if isinstance(t, Rep): return Rep(t.word, subst_lin(t.n, v, e))
    return t
def subst(seq, v, e): return [subst_tok(t, v, e) for t in seq]
def inst(tmpl, var):
    return [subst_tok(t, 'k', Lin(var)) for t in tmpl]
def toks_vars(seq):
    s = []
    for t in seq:
        if isinstance(t, Rep):
            for v in t.n.c:
                if v not in s: s.append(v)
    return s

def tstr(seq): return ' '.join(map(str, seq))

# ---------------- crossing rules
RULES = {}
MAXN = 14
def discover(state, tmpl, side, ctx_tokens):
    """side 'r': region to the right of head (head reads its first cell); ctx_tokens = left tail of config.
    returns (n, newtmpl) or None"""
    for n in range(0, MAXN + 1):
        if side == 'r':
            if n > len(ctx_tokens): break
            u = ctx_tokens[len(ctx_tokens) - n:] if n else []
        else:
            if n > len(ctx_tokens): break
            u = ctx_tokens[:n]
        if any(isinstance(t, (Ctx, Blank)) for t in u): break
        key = (state, tmpl, side, tuple(u))
        if key in RULES:
            r = RULES[key]
            if r is not None: return n, r
            continue
        res = _try(state, tmpl, side, list(u))
        RULES[key] = res
        if res == 'more': RULES[key] = None; continue
        if res is not None: return n, res
        # failure other than needing more context: keep trying larger n? a failure (halt, split) won't be fixed
        RULES[key] = None
    return None

def _try(state, tmpl, side, u):
    X, Y = Ctx('X'), Ctx('Y')
    e = inst(tmpl, 'k')
    if side == 'r': c = Config([X] + u, state, e + [Y])
    else: c = Config([X] + e, state, u + [Y])
    try:
        run(M, c, lambda cf: False, max_moves=5000, rotate=True)
    except TouchContext as ex:
        t = ex.args[0]
        if side == 'r':
            if t != Y: return 'more'
            if c.state != state: return None
            L = canon(c.left); U = canon([X] + u)
            # L must be [X] + T' + u  : compare suffix
            nu = len(canon(u)) if u else 0
            cu = canon(u) if u else []
            if L[len(L) - nu:] != cu or L[0] != X: return None
            Tp = L[1:len(L) - nu]
            if not Tp: return None
            if any(isinstance(z, Ctx) for z in Tp): return None
            if c.right != [Y] and canon(c.right) != [Y]: return None
            return tuple(Tp)
        else:
            if t != X: return 'more'
            if c.state != state: return None
            R = canon(c.right); cu = canon(u) if u else []
            if R[:len(cu)] != cu or R[-1] != Y: return None
            Tp = R[len(cu):-1]
            if not Tp or any(isinstance(z, Ctx) for z in Tp): return None
            if canon(c.left) != [X]: return None
            return tuple(Tp)
    except (NeedSplit, Halted, RuntimeError, ValueError):
        return None
    return None

# ---------------- normalisation / widening
def normalize_side(seq, side):
    seq = canon(seq)
    changed = True
    while changed:
        changed = False
        for i in range(len(seq) - 1):
            if isinstance(seq[i], Region) and isinstance(seq[i + 1], Region) and seq[i].tmpl == seq[i + 1].tmpl:
                seq[i:i + 2] = [seq[i]]; changed = True; break
        if changed: continue
        # explicit instance next to a region of the same template -> absorb (sound widening)
        for i, t in enumerate(seq):
            if not isinstance(t, Region): continue
            L = len(t.tmpl)
            for j0, j1 in ((i - L, i), (i + 1, i + 1 + L)):
                if j0 < 0 or j1 > len(seq): continue
                seg = seq[j0:j1]
                if matches_tmpl(seg, t.tmpl):
                    if j0 < i: seq[j0:i + 1] = [t]
                    else: seq[i:j1] = [t]
                    changed = True; break
            if changed: break
    return seq

def matches_tmpl(seg, tmpl):
    if len(seg) != len(tmpl): return False
    var = None
    for a, b in zip(seg, tmpl):
        if isinstance(b, Rep):
            if not isinstance(a, Rep) or a.word != b.word: return False
            # b.n = c*k + d ; a.n must be c*x + d with x a single fresh var (only in this place) -- accept any Lin with
            # a.n - d having nonneg coefficients: sound widening only if a.n ranges within {c*k+d}; require same form
            bk = b.n.c.get('k', 0); bd = b.n.k
            an = a.n
            if an.k != bd: return False
            if len(an.c) != 1: return False
            (v, cc), = an.c.items()
            if cc != bk: return False
            if var is not None and var != v: return False
            var = v
        else:
            if a != b: return False
    return True

def key_of(c):
    L = normalize_side(c.left, 'l'); R = normalize_side(c.right, 'r')
    vs = toks_vars(L + R)
    ren = {v: f'n{i}' for i, v in enumerate(vs)}
    def rn(seq): 
        out = []
        for t in seq:
            if isinstance(t, Rep):
                l = Lin(t.n.k, {ren[v]: a for v, a in t.n.c.items()}); out.append(Rep(t.word, l))
            else: out.append(t)
        return out
    return tstr(rn(L)) + f' {STATES[c.state]}> ' + tstr(rn(R)), L, R

# ---------------- exploration
def explore(start, max_events=20000, max_len=80, verbose=False):
    seen = {}
    work = collections.deque([start])
    halts = []; stats = collections.Counter(); big = 0
    while work and len(seen) < max_events:
        c = work.popleft()
        k, L, R = key_of(c)
        if k in seen: continue
        seen[k] = 1
        if len(L) + len(R) > max_len: big += 1; continue
        c = Config(L, c.state, R)
        try:
            run(M, c, lambda cf: False, max_moves=200000, rotate=True)
        except Halted as ex:
            halts.append(k); stats['halt'] += 1; continue
        except NeedSplit as ex:
            rep = ex.args[0]
            vs = list(rep.n.c)
            if not vs: stats['weird'] += 1; continue
            v = vs[0]
            for e in (Lin(0), Lin(v) + 1):
                work.append(Config(subst(c.left, v, e), c.state, subst(c.right, v, e)))
            stats['split'] += 1; continue
        except TouchContext as ex:
            t = ex.args[0]
            if not isinstance(t, Region): stats['ctx?'] += 1; continue
            side = 'r' if (c.right and canon(c.right)[0] == t) else 'l'
            if side == 'r':
                r = discover(c.state, t.tmpl, 'r', [x for x in c.left if True])
                if r:
                    n, tp = r
                    nl = c.left[:len(c.left) - n] + [Region(name='R', tmpl=tp)] + c.left[len(c.left) - n:]
                    nr = canon(c.right)[1:]
                    work.append(Config(nl, c.state, nr)); stats['cross'] += 1; continue
                # unfold
                cr = canon(c.right)[1:]
                work.append(Config(c.left, c.state, cr))
                v = fresh(); work.append(Config(c.left, c.state, inst(t.tmpl, v) + [t] + cr)); stats['unfold'] += 1
            else:
                cl = canon(c.left)
                r = discover(c.state, t.tmpl, 'l', list(c.right))
                if r:
                    n, tp = r
                    nr = c.right[:n] + [Region(name='R', tmpl=tp)] + c.right[n:]
                    work.append(Config(cl[:-1], c.state, nr)); stats['cross'] += 1; continue
                work.append(Config(cl[:-1], c.state, c.right))
                v = fresh(); work.append(Config(cl[:-1] + [t] + inst(t.tmpl, v), c.state, c.right)); stats['unfold'] += 1
        except RuntimeError:
            stats['long'] += 1
    return seen, halts, stats, big, work
