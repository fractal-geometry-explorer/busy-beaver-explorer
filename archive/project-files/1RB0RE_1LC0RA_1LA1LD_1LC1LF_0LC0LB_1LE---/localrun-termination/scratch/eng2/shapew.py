"""shape widening: keep run lengths exact until a shape has more than K variants, then widen the differing runs."""
import os
from bbtools.symtm import Config, Rep, Lin, canon, Ctx, Blank
K = int(os.environ.get('SHAPEK', '3'))
SMALL = int(os.environ.get('SHAPESMALL', '0'))

def split_runs(seq):
    """-> list of items: ('run', ('lit', n) | ('sym', k)) or ('x', element)."""
    out = []; cur = None
    for t in canon(list(seq)):
        if t == 1:
            if cur is None: cur = ['lit', 0, 0]
            cur[1] += 1; continue
        if isinstance(t, Rep) and set(t.word) == {1} and not t.n.is_const():
            if cur is None: cur = ['lit', 0, 0]
            cur[0] = 'sym'; cur[1] += t.n.k * len(t.word); continue
        if isinstance(t, Rep) and set(t.word) == {1}:
            if cur is None: cur = ['lit', 0, 0]
            cur[1] += t.n.k * len(t.word); continue
        if cur is not None: emit(out, cur); cur = None
        out.append(('x', t))
    if cur is not None: emit(out, cur)
    return out
def emit(out, cur):
    if cur[0] == 'lit' and cur[1] < SMALL: out.extend([('x', 1)] * cur[1])
    else: out.append(('run', (cur[0], cur[1])))

def shape_vec(cfg):
    L = split_runs(cfg.left); R = split_runs(cfg.right)
    sh = (tuple('r' if a == 'run' else repr(b) for a, b in L), cfg.state,
          tuple('r' if a == 'run' else repr(b) for a, b in R))
    vec = tuple(b for a, b in L if a == 'run') + tuple(b for a, b in R if a == 'run')
    return str(sh), vec, len([1 for a, b in L if a == 'run'])

def covers(w, v):
    for (a, m), (b, n) in zip(w, v):
        if a == 'lit':
            if (b, n) != (a, m): return False
        elif n < m: return False
    return True

def join(vecs):
    out = []
    for col in zip(*vecs):
        if all(c == col[0] for c in col): out.append(col[0])
        else: out.append(('sym', max(SMALL, min(n for _, n in col))) if all(n >= SMALL for _, n in col) else ('sym', min(n for _, n in col)))
    return tuple(out)

def rebuild(cfg, vec, nl, fresh):
    def rb(items, vs):
        out = []; i = 0
        for a, b in items:
            if a == 'run':
                kind, n = vs[i]; i += 1
                if kind == 'lit': out.extend([1] * n)
                else: out.append(Rep((1,), Lin(fresh('w')) + n))
            else: out.append(b)
        return out
    return Config(rb(split_runs(cfg.left), vec[:nl]), cfg.state, rb(split_runs(cfg.right), vec[nl:]))

class ShapeTable:
    def __init__(self): self.var = {}; self.wid = {}
    def lookup(self, cfg, fresh, renorm):
        """-> (cfg' covering cfg, True if cfg' is an already widened representative)."""
        sh, vec, nl = shape_vec(cfg)
        for w in self.wid.get(sh, []):
            if covers(w, vec): return renorm(rebuild(cfg, w, nl, fresh))
        lst = self.var.setdefault(sh, [])
        if vec in lst: return cfg
        if len(lst) < K:
            lst.append(vec); return cfg
        w = join(lst + [vec])
        self.wid.setdefault(sh, []).append(w)
        return renorm(rebuild(cfg, w, nl, fresh))
