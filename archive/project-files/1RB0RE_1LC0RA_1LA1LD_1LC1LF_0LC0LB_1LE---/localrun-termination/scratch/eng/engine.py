"""Symbolic exploration of the local run of 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---.

Tape: Lw | (01)^4 | 1 | P | ... head ... | Y
  Lw: outside the window (touching it = exit), P: swept tokens (0 1 | 0 1 1)*, Y: a tail (blocks 0 1^c, then 0^inf).
"""
import sys, itertools
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py')
from bbtools.machine import Machine
from bbtools.symtm import (Config, Rep, Ctx, Blank, Lin, lin, step, try_cross, try_rotate, canon,
                           TouchContext, NeedSplit, Halted)
M = Machine.parse("1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---")
S = 'ABCDEF'
LBIG = 9          # lead counts >= LBIG are abstracted as v + LBIG
NESTED_OUT = (3, 5, 9)

class Ctr:
    n = 0
def fresh(p='v'):
    Ctr.n += 1
    return f"{p}{Ctr.n}"

def subst_tok(t, v, e):
    if isinstance(t, Rep):
        n = t.n
        if v in n.c:
            a = n.c[v]
            n2 = Lin(n.k, {k: c for k, c in n.c.items() if k != v}) + a * lin(e)
            return Rep(t.word, n2)
    return t
def subst(cfg, v, e):
    c = cfg.copy()
    c.left = [subst_tok(t, v, e) for t in c.left]
    c.right = [subst_tok(t, v, e) for t in c.right]
    return c

def safe_step(cfg):
    """One step (or shift rule).  Returns ('ok',) | ('touchR', ctx) | ('touchL', ctx, state, written) |
    ('split', var) | ('halt',)."""
    c2 = cfg.copy()
    try:
        x = try_cross(M, c2)
        if x is None:
            c3 = cfg.copy()
            rot = try_rotate(c3)
            if rot is not None:
                x = try_cross(M, c3)
                if x is not None:
                    c2 = c3
        if x is None:
            c2 = cfg.copy()
            step(M, c2)
    except TouchContext as e:
        ctx = e.args[0]
        # which side?
        if cfg.right and isinstance(cfg.right[0], Ctx) and cfg.right[0] == ctx:
            return ('touchR', ctx)
        # left move into ctx: compute the transition on the head cell
        c4 = cfg.copy()
        from bbtools.symtm import _unroll_front
        try:
            sym = _unroll_front(c4.right)
        except NeedSplit as ns:
            return ('split', ns.args[0])
        tr = M.table[c4.state][sym]
        if tr is None:
            return ('halt',)
        w, d, s = tr
        c4.right[0] = w
        c4.state = s
        return ('touchL', ctx, c4)
    except NeedSplit as ns:
        return ('split', ns.args[0])
    except Halted:
        return ('halt',)
    cfg.left, cfg.right, cfg.state, cfg.steps = c2.left, c2.right, c2.state, c2.steps
    return ('ok',)

# ---------------------------------------------------------------- normal forms
def expand_const(seq):
    out = []
    for t in seq:
        if isinstance(t, Rep) and t.n.is_const():
            out.extend(list(t.word) * t.n.k)
        else:
            out.append(t)
    return out

def parse_tokens(items):
    """items: ints or symbolic Reps; True if they form complete tokens (0 1 | 0 1 1)+ (or empty)."""
    i = 0
    while i < len(items):
        t = items[i]
        if isinstance(t, Rep):
            if t.word in ((0, 1), (0, 1, 1)):
                i += 1; continue
            return False
        if t != 0: return False
        if i + 1 >= len(items) or items[i + 1] != 1: return False
        i += 2
        if i < len(items) and items[i] == 1:
            i += 1
    return True

def token_prefix(items):
    """length of the longest prefix of items made of complete tokens, each followed by a 0 in items."""
    i = 0; best = 0
    while i < len(items):
        t = items[i]
        if isinstance(t, Rep):
            if t.word in ((0, 1), (0, 1, 1)) and i + 1 < len(items) and items[i + 1] == 0:
                i += 1; best = i; continue
            break
        if t != 0 or i + 1 >= len(items) or items[i + 1] != 1: break
        j = i + 2
        if j < len(items) and items[j] == 1: j += 1
        if j < len(items) and items[j] == 0:
            i = j; best = i; continue
        break
    return best

def fold_left(left):
    """[Lw, (01)^4, 1, (P), tokens..., rest] -> [Lw, (01)^4, 1, P, rest]."""
    l = expand_const(left)
    if len(l) < 10 or l[0] != Ctx('Lw') or l[1:9] != [0, 1] * 4 or l[9] != 1:
        return left
    k = 10
    hasP = len(l) > 10 and isinstance(l[10], Ctx)
    if hasP: k = 11
    n = token_prefix(l[k:])
    if n == 0 and hasP: return l
    if n == 0 and not hasP:
        return l
    return l[:10] + [Ctx('P')] + l[k + n:]
def is_block_start_suffix(items):
    """items (before Ctx Y / Blank): complete blocks 0 1^c ..."""
    i = 0
    if not items: return True
    while i < len(items):
        t = items[i]
        if isinstance(t, Rep):
            if t.word in ((0, 1), (0, 1, 1)) or (t.word == (0,) and False):
                i += 1; continue
            return False
        if t != 0: return False
        i += 1
        while i < len(items) and (items[i] == 1 or (isinstance(items[i], Rep) and items[i].word == (1,))):
            i += 1
    return True

def fold_right(right):
    """[head part..., blocks..., Ctx Y | Blank] -> [head part..., Ctx Y] (max folding, the head cell kept)."""
    if not right: return right
    end = right[-1]
    body = expand_const(right[:-1])
    for i in range(1, len(body) + 1):
        if i < len(body) and body[i] != 0 and not (isinstance(body[i], Rep) and body[i].word in ((0, 1), (0, 1, 1))):
            continue
        if is_block_start_suffix(body[i:]):
            if i == len(body) and isinstance(end, Ctx):
                return body + [end]
            return body[:i] + [Ctx('Y')]
    return body + [end]

def abstract_lead(right):
    """the run of ones at the start of `right`: constant >= LBIG becomes (1)^(v + LBIG)."""
    body = expand_const(right)
    i = 0; k = 0; syms = []
    while i < len(body) and (body[i] == 1 or (isinstance(body[i], Rep) and body[i].word == (1,))):
        if body[i] == 1: k += 1
        else: syms.append(body[i].n)
        i += 1
    tot = Lin(k)
    for s in syms: tot = tot + s
    if tot.is_const() and tot.k < LBIG:
        return [1] * tot.k + body[i:], tot
    if tot.is_const() or tot.k >= LBIG:
        return [Rep((1,), Lin('L') + LBIG)] + body[i:], Lin('L') + LBIG
    # symbolic with small constant: one variable
    return [Rep((1,), Lin('L') + tot.k)] + body[i:], Lin('L') + tot.k

def key_of(left, state, right):
    def s(seq): return ' '.join(map(str, seq))
    return s(left) + f' {S[state]}> ' + s(right)

def normalize(cfg):
    left = canon(fold_left(canon(cfg.left)))
    right = fold_right(canon(cfg.right))
    right, lead = abstract_lead(right)
    right = canon(right)
    # rename remaining variables (not L) canonically
    vs = []
    for t in left + right:
        if isinstance(t, Rep):
            for v in sorted(t.n.c):
                if v not in vs and v != 'L': vs.append(v)
    c = Config(left, cfg.state, right)
    for i, v in enumerate(vs):
        c = subst(c, v, Lin(f"x{i}"))
    # rename Y contexts
    c.right = [Ctx('Y') if isinstance(t, Ctx) else t for t in c.right]
    c.left = [Ctx('P') if isinstance(t, Ctx) and t.name.startswith('P') else t for t in c.left]
    return c

# ---------------------------------------------------------------- exploration
def nested_pattern(cfg, root):
    """B> 1 1 Y with at least four (0 1) pairs on the left (not the root)."""
    if root or cfg.state != 1: return False
    r = expand_const(cfg.right)
    if len(r) != 3 or r[0] != 1 or r[1] != 1 or not isinstance(r[2], Ctx): return False
    l = expand_const(cfg.left)
    # last 8 cells literal 0 1 0 1 0 1 0 1, or a symbolic (01)^n with enough
    tail = l[-8:]
    return len(tail) == 8 and tail == [0, 1] * 4

def drop_cells(left, n):
    l = expand_const(left)
    return l[:-n]

class Explorer:
    def __init__(self, maxmoves=4000):
        self.seen = {}      # key -> node id
        self.nodes = []     # configs
        self.edges = []     # (src, kind, info, dst or leaf)
        self.leaves = []
        self.maxmoves = maxmoves
    def node(self, cfg):
        c = normalize(cfg)
        k = str(c)
        if k in self.seen: return self.seen[k], False
        self.seen[k] = len(self.nodes); self.nodes.append(c)
        return self.seen[k], True
    def explore(self, start):
        todo = []
        nid, new = self.node(start)
        todo.append((nid, start.copy(), True))
        while todo:
            nid, cfg, root = todo.pop()
            for kind, child, info in self.run_from(cfg, root):
                if kind in ('exit', 'halt', 'stuck'):
                    self.edges.append((nid, kind, info, None)); continue
                cid, new = self.node(child)
                self.edges.append((nid, kind, info, cid))
                if new:
                    todo.append((cid, self.nodes[cid].copy(), False))
            if len(self.nodes) > 3000:
                print('too many nodes'); break
    def run_from(self, cfg, root):
        """Run until a checkpoint; return list of (kind, child cfg, info)."""
        cfg = cfg.copy()
        for mv in range(self.maxmoves):
            if nested_pattern(cfg, root and mv == 0):
                l = drop_cells(cfg.left, 8)
                outs = [('nested-halt', None, None)]
                for a in NESTED_OUT:
                    O = [1] * a + [Ctx('Ynew')]
                    if isinstance(l[-1], Ctx):
                        # touchL right away
                        outs.append(('nested', Config(l, 2, O), a))
                    else:
                        outs.append(('nested', Config(l[:-1], 2, [l[-1]] + O), a))
                return [('halt', None, 'nested') if k == 'nested-halt' else ('nested', c, a) for k, c, a in outs]
            r = safe_step(cfg)
            if r[0] == 'ok': continue
            if r[0] == 'halt': return [('halt', None, S[cfg.state])]
            if r[0] == 'split':
                rep = r[1]; v = sorted(rep.n.c)[0]
                return [('split0', subst(cfg, v, Lin(0)), v), ('split1', subst(cfg, v, Lin(v) + 1), v)]
            if r[0] == 'touchR':
                ctx = r[1]
                i = cfg.right.index(ctx)
                c0 = cfg.copy(); c0.right = cfg.right[:i] + [Blank()]
                c1 = cfg.copy(); y = fresh('c'); c1.right = cfg.right[:i] + [0, Rep((1,), Lin(y)), Ctx('Y' + y)]
                return [('Yend', c0, None), ('Yblock', c1, None)]
            if r[0] == 'touchL':
                ctx, c4 = r[1], r[2]
                if ctx.name == 'Lw':
                    return [('exit', None, S[c4.state])]
                if ctx.name.startswith('P'):
                    out = []
                    i = cfg.left.index(ctx)
                    # P empty
                    c0 = cfg.copy(); c0.left = cfg.left[:i] + cfg.left[i + 1:]
                    out.append(('Pempty', c0, None))
                    for tok in ((0, 1), (0, 1, 1)):
                        c1 = cfg.copy(); c1.left = cfg.left[:i + 1] + list(tok) + cfg.left[i + 1:]
                        out.append(('Ptok%d' % (len(tok) - 1), c1, None))
                    return out
                if ctx.name == 'Ynew':
                    return [('stuck', None, 'touch Ynew on left?')]
                return [('stuck', None, str(ctx))]
        return [('stuck', None, 'maxmoves ' + str(cfg))]
