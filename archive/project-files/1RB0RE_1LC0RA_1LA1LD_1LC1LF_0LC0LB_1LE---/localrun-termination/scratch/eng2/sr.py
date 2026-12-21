"""Symbolic exploration of a sweep run (SR) of 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---, with child sweep runs
replaced by summaries.  Tape: L | region | R.  L: cells left of the SR start (touch = exit), R: arbitrary tape."""
import sys, os
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py')
from bbtools.machine import Machine
from bbtools.symtm import (Config, Rep, Ctx, Blank, Lin, lin, step, try_cross, canon,
                           TouchContext, NeedSplit, Halted, _unroll_front, _unroll_back)
M = Machine.parse("1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---")
S = 'ABCDEF'
ROOTWALL = False
MERGELEFT = int(__import__('os').environ.get('MERGELEFT', '0'))
PSSTOP = False
KEEPRUNS = int(__import__('os').environ.get('KEEPRUNS', '3'))
TRUNCB = int(__import__('os').environ.get('TRUNCB', '0'))
KEEPTOK = int(__import__('os').environ.get('KEEPTOK', '0'))
KEEPFIRST = int(__import__('os').environ.get('KEEPFIRST', '1'))
TRUNC = int(__import__('os').environ.get('TRUNC', '0'))
WIDEN = int(__import__('os').environ.get('WIDEN', '6'))
SHAPEW = int(os.environ.get('SHAPEW', '0'))
if SHAPEW: WIDEN = 40
import shapew
KEYTAB = shapew.ShapeTable()

class G:
    n = 0
def fresh(p='v'):
    G.n += 1
    return f"{p}{G.n}"

def subst_tok(t, v, e):
    if isinstance(t, Rep) and v in t.n.c:
        a = t.n.c[v]
        n2 = Lin(t.n.k, {k: c for k, c in t.n.c.items() if k != v}) + a * lin(e)
        return Rep(t.word, n2)
    return t
def subst(cfg, v, e):
    c = cfg.copy()
    c.left = [subst_tok(t, v, e) for t in c.left]
    c.right = [subst_tok(t, v, e) for t in c.right]
    return c

def expand_const(seq):
    out = []
    for t in seq:
        if isinstance(t, Rep) and t.n.is_const():
            out.extend(list(t.word) * t.n.k)
        else:
            out.append(t)
    return out

# ------------------------------------------------------------------ one move
def move(cfg):
    """('ok',) | ('touchR', ctx) | ('touchL', ctx, state_after, right_after) | ('split', rep) | ('halt',)"""
    c2 = cfg.copy()
    try:
        x = try_cross(M, c2)
        if x is None:
            c2 = cfg.copy()
            step(M, c2)
    except TouchContext as e:
        ctx = e.args[0]
        rr = list(cfg.right)
        try:
            _unroll_front(rr)
        except TouchContext as e2:
            return ('touchR', e2.args[0])
        except NeedSplit as ns:
            return ('split', ns.args[0])
        # left move into a context: do the write and state change by hand
        c4 = cfg.copy()
        try:
            sym = _unroll_front(c4.right)
        except NeedSplit as ns:
            return ('split', ns.args[0])
        tr = M.table[c4.state][sym]
        if tr is None:
            return ('halt',)
        w, d, s = tr
        c4.right[0] = w
        return ('touchL', ctx, s, c4)
    except NeedSplit as ns:
        return ('split', ns.args[0])
    except Halted:
        return ('halt',)
    cfg.left, cfg.right, cfg.state, cfg.steps = c2.left, c2.right, c2.state, c2.steps
    return ('ok',)

# ------------------------------------------------------------------ normal form
TOKCTX = ('P', 'Q1', 'Q2')
QLIT = int(os.environ.get('QLIT', '0'))
QREP = int(os.environ.get('QREP', '0'))
def fold_tokens(left):
    """L [first token] (token items)* rest: runs of equal tokens become Q1 = (1 0)^n, Q2 = (1 1 0)^n (n >= 1),
    the KEEPRUNS runs nearest the head are kept typed, older ones merge into P (any nonempty token word)."""
    l = expand_const(left)
    if not l or l[0] != Ctx('L'):
        return left
    k = 1
    if QREP and len(l) > 1 and isinstance(l[1], Rep) and l[1].word in ((1, 0), (1, 1, 0)) and l[1].n.k >= 1:
        t = l[1]; l = l[:1] + list(t.word) + [Rep(t.word, t.n - 1)] + l[2:]
    if l[1:9] == [0, 1] * 4 and ROOTWALL: k = 9
    elif KEEPFIRST:
        if l[1:3] == [1, 0]: k = 3
        elif l[1:4] == [1, 1, 0]: k = 4
        elif QREP and len(l) > 1 and isinstance(l[1], Rep) and l[1].word in ((1, 0), (1, 1, 0)): k = 1
        else: return l
    # parse token items
    items = []; i = k
    while i < len(l):
        t = l[i]
        if isinstance(t, Ctx) and t.name in TOKCTX:
            items.append(t.name); i += 1; continue
        if QREP and isinstance(t, Rep) and t.word in ((1, 0), (1, 1, 0)):
            items.append(('Q%d' % (len(t.word) - 1), t.n.k)); i += 1; continue
        j = i; c = 0
        while j < len(l) and l[j] == 1: j += 1; c += 1
        if c in (1, 2) and j < len(l) and l[j] == 0:
            items.append(str(c)); i = j + 1; continue
        break
    rest = l[i:]
    if not items:
        return l
    # runs: [type, many]
    runs = []
    for it in items:
        if isinstance(it, tuple):   # symbolic token run with lower bound
            ty = it[0][1]; many = True; cnt = it[1]; sym = True
        else:
            ty = {'1': '1', 'Q1': '1', '2': '2', 'Q2': '2', 'P': 'P'}[it]
            many = it in ('Q1', 'Q2', 'P'); cnt = 1 if not many else 10**6; sym = many
        if runs and runs[-1][0] == ty:
            runs[-1][1] = True; runs[-1][2] += cnt; runs[-1][3] = runs[-1][3] or sym
        else:
            runs.append([ty, many, cnt, sym])
    if len(runs) > KEEPRUNS:
        old = runs[:len(runs) - KEEPRUNS]
        runs = [['P', True, 10**6, True]] + runs[len(runs) - KEEPRUNS:]
        # merge a P run following
        if len(runs) > 1 and runs[1][0] == 'P': runs.pop(1)
    out = l[:k]
    for ty, many, cnt, sym in runs:
        w = (1, 0) if ty == '1' else (1, 1, 0)
        if ty == 'P': out.append(Ctx('P'))
        elif QREP and many and not sym and cnt <= QLIT: out.extend(list(w) * cnt)
        elif QREP and many: out.append(Rep(w, Lin(fresh('q')) + min(cnt, QLIT + 1)))
        elif many and cnt <= QLIT: out.extend(([1, 0] if ty == '1' else [1, 1, 0]) * cnt)
        elif many: out.append(Ctx('Q' + ty))
        else: out.extend([1, 0] if ty == '1' else [1, 1, 0])
    return out + rest

def widen(seq):
    """maximal runs of ones (literal or repeated): a constant run shorter than WIDEN stays literal, anything else
    becomes (1)^(w + min(k, WIDEN)) with one fresh variable w."""
    s = canon(seq); out = []; tot = None
    def flush():
        nonlocal tot
        if tot is None: return
        if tot.is_const() and tot.k < WIDEN:
            out.extend([1] * tot.k)
        else:
            out.append(Rep((1,), Lin(fresh('w')) + min(tot.k, WIDEN)))
        tot = None
    for t in s:
        if t == 1 or (isinstance(t, Rep) and set(t.word) == {1}):
            n = Lin(1) if t == 1 else len(t.word) * t.n
            tot = n if tot is None else tot + n
            continue
        flush(); out.append(t)
    flush()
    return out

FOLDLOG = []
WALLW = int(__import__('os').environ.get('WALLW', '0'))
def compress_walls(seq):
    """runs of >= WALLW literal pairs 0 1 become (01)^(w + WALLW)."""
    if not WALLW: return seq
    out = []; i = 0; s = list(seq)
    while i < len(s):
        j = i
        while j + 1 < len(s) and s[j] == 0 and s[j + 1] == 1: j += 2
        n = (j - i) // 2
        if n >= WALLW:
            out.append(Rep((0, 1), Lin(fresh('p')) + WALLW)); i = j
        else:
            out.append(s[i]); i += 1
    return canon(out)

def merge_reps(seq, keep=2):
    """a symbolic repeat (w)^n next to literal copies of w absorbs them: (w)^(fresh + min(total const, keep))."""
    s = canon(seq); changed = True
    while changed:
        changed = False
        for i, t in enumerate(s):
            if not (isinstance(t, Rep) and not t.n.is_const() and len(t.word) > 1): continue
            L = len(t.word); j = i + 1; m = 0
            while s[j:j + L] == list(t.word): j += L; m += 1
            if m > 0 or t.n.k > keep or len(t.n.c) > 1:
                tot = t.n.k + m
                s[i:j] = [Rep(t.word, Lin(fresh('m')) + min(tot, keep))]
                if m > 0: changed = True; break
    return s

class NOCUT:
    on = False
def cut_right(right):
    """(kept, rest): the right side is cut after TRUNCB blocks (or TRUNC cells); rest = [] when nothing is cut."""
    if TRUNCB:
        zeros = 0
        for i, t in enumerate(right):
            if t == 0 or isinstance(t, Rep) and 0 in t.word:
                zeros += 1
                if zeros > TRUNCB and not isinstance(right[-1], Blank) or zeros > TRUNCB + 2:
                    return right[:i], right[i:]
    elif TRUNC and len(right) > TRUNC:
        return right[:TRUNC], right[TRUNC:]
    return right, []
def aligned(rest):
    """rest is block-aligned: 0 (1-runs) ... 0 ... then R or 0^inf."""
    if not rest or rest[0] != 0: return False
    for t in rest[:-1]:
        if not (t in (0, 1) or isinstance(t, Rep) and set(t.word) == {1}): return False
    e = rest[-1]
    return isinstance(e, Blank) or isinstance(e, Ctx) and e.name in ('R', 'Ru')
UNTOUCHED = {'R': 'Ru', 'Z': 'Zu', 'Ru': 'Ru', 'Zu': 'Zu'}
TOUCHED = {'Ru': 'R', 'Zu': 'Z', 'R': 'R', 'Z': 'Z'}

def normalize(cfg):
    l0 = merge_reps(canon(cfg.left)) if MERGELEFT else canon(cfg.left)
    l1 = fold_tokens(l0)
    if expand_const(l1) != expand_const(l0): FOLDLOG.append(len(expand_const(l0)) - len(expand_const(l1)) + 1)
    left = widen(l1)
    right = compress_walls(widen(canon(cfg.right)))
    if not NOCUT.on:
        kept, rest = cut_right(right)
        if rest: right = kept + [Ctx('R' if aligned(rest) else 'Z')]
    c = Config(left, cfg.state, right)
    vs = []
    for t in c.left + c.right:
        if isinstance(t, Rep):
            for v in sorted(t.n.c):
                if v not in vs: vs.append(v)
    tmp = c
    for i, v in enumerate(vs):
        tmp = subst(tmp, v, Lin(f"_t{i}"))
    for i, v in enumerate(vs):
        tmp = subst(tmp, f"_t{i}", Lin(f"x{i}"))
    return tmp

def renorm(cfg):
    """rename variables x0, x1, ... in order (no folding or widening)."""
    vs = []
    for t in cfg.left + cfg.right:
        if isinstance(t, Rep):
            for v in sorted(t.n.c):
                if v not in vs: vs.append(v)
    tmp = cfg
    for i, v in enumerate(vs): tmp = subst(tmp, v, Lin(f"_t{i}"))
    for i, v in enumerate(vs): tmp = subst(tmp, f"_t{i}", Lin(f"x{i}"))
    return Config(canon(tmp.left), tmp.state, canon(tmp.right))

# ------------------------------------------------------------------ child calls
def is_call(cfg):
    if cfg.state != 0: return False
    r = expand_const(cfg.right[:6])
    if len(r) < 3 or r[0] != 0 or r[1] != 1: return False
    if not (r[2] == 0 or (r[2] == 1 and len(r) > 3 and r[3] == 0)): return False
    l = expand_const(cfg.left[-2:])
    return bool(l) and l[-1] == 1

class Explorer:
    def __init__(self, summaries, maxmoves=5000, maxnodes=5000):
        self.summ = summaries          # dict: child key -> list of (state, prefix list)
        self.seen = {}; self.nodes = []; self.edges = []
        self.exits = {}                # (state, prefix tuple) -> count
        self.maxmoves = maxmoves; self.maxnodes = maxnodes
        self.problems = []; self.exstruct = []; self.calls = set()
    def node(self, cfg):
        FOLDLOG.clear()
        c = normalize(cfg)
        if SHAPEW:
            if not hasattr(self, 'tab'): self.tab = shapew.ShapeTable()
            c = self.tab.lookup(c, fresh, renorm)
        k = str(c)
        self.lastfold = sum(FOLDLOG)
        if k in self.seen: return self.seen[k], False
        self.seen[k] = len(self.nodes); self.nodes.append(c)
        return self.seen[k], True
    def explore(self, starts):
        todo = []; self.nstart = len(starts)
        for s in starts:
            nid, new = self.node(s)
            if new: todo.append(nid)
        while todo:
            nid = todo.pop()
            for kind, child, info in self.run_from(self.nodes[nid].copy(), first=(nid < self.nstart)):
                if child is None:
                    self.edges.append((nid, kind, info, None)); continue
                cid, new = self.node(child)
                self.edges.append((nid, kind + ('+fold%d' % self.lastfold if self.lastfold else ''), info, cid))
                if new: todo.append(cid)
            if len(self.nodes) > self.maxnodes:
                print('too many nodes'); return False
        return True
    def run_from(self, cfg, first):
        """cfg is a node (a configuration about to touch a context, split, call or start).  Branch on the first
        event, then run each branch to its next event; return (label, next node config or None, info)."""
        out = []
        for lab, c in self.branches(cfg, first):
            if c is None:
                out.append(lab); continue
            out.append(self.advance(lab, c))
        return out
    def branches(self, cfg, first):
        """the alternatives at cfg's next event, as (label, cfg) or ((kind, None, info), None) for leaves."""
        cfg = cfg.copy()
        for mv in range(self.maxmoves):
            if PSSTOP and cfg.state == 5 and all(isinstance(t, Blank) for t in canon(cfg.left)):
                r0 = expand_const(cfg.right[:2])
                if r0 and r0[0] == 0:
                    return [(('PS', None, str(canon(cfg.right))[:60]), None)]
            if is_call(cfg) and not (first and mv == 0 and self.is_start(cfg)):
                out = [(('childhalt', None, 'F'), None)]
                for cs in call_splits(cfg):
                  l = list(cs.left); _unroll_back(l); nb = l.pop()
                  key, rem = child_key_rem(cs)
                  self.calls.add(key)
                  for (s, pre, tail) in self.summ_of(key):
                      pre2 = []
                      for t in pre:
                          if isinstance(t, Rep) and not t.n.is_const():
                              t = Rep(t.word, Lin(fresh('y')) + t.n.k)
                          pre2.append(t)
                      if tail == 'U' and rem is not None: rest = list(rem)
                      elif tail == 'R': rest = [Ctx('R')]
                      elif tail == 'B': rest = [Blank()]
                      else: rest = [Ctx('Z')]
                      out.append(('child' + S[s], Config(l, s, [nb] + pre2 + rest)))
                return out
            r = move(cfg)
            if r[0] == 'ok': continue
            if r[0] == 'halt': return [(('halt', None, S[cfg.state]), None)]
            if r[0] == 'split':
                rep = r[1]; v = sorted(rep.n.c)[0]
                return [('s0', subst(cfg, v, Lin(0))), ('s1', subst(cfg, v, Lin(v) + 1))]
            if r[0] == 'touchR':
                ctx = r[1]; cfg.right = canon(cfg.right); i = cfg.right.index(ctx)
                c0 = cfg.copy(); c0.right = cfg.right[:i] + [Blank()]
                ctx = Ctx(TOUCHED.get(ctx.name, ctx.name))
                if ctx.name == 'R':
                    c1 = cfg.copy(); y = fresh('c'); c1.right = cfg.right[:i] + [0, Rep((1,), Lin(y)), ctx]
                    return [('Rend', c0), ('Rblock', c1)]
                cz0 = cfg.copy(); cz0.right = cfg.right[:i] + [0, ctx]
                cz1 = cfg.copy(); cz1.right = cfg.right[:i] + [1, ctx]
                return [('Zend', c0), ('Z0', cz0), ('Z1', cz1)]
            if r[0] == 'touchL':
                ctx, s, c4 = r[1], r[2], r[3]
                if ctx.name == 'L':
                    key = (S[s], str(canon(c4.right))[:80])
                    self.exits[key] = self.exits.get(key, 0) + 1
                    self.exstruct.append((s, canon(c4.right)))
                    return [(('exit' + S[s], None, str(canon(c4.right))), None)]
                if ctx.name in TOKCTX:
                    i = cfg.left.index(ctx); out = []
                    toks = {'P': ((1, 0), (1, 1, 0)), 'Q1': ((1, 0),), 'Q2': ((1, 1, 0),)}[ctx.name]
                    for tok in toks:
                        c0 = cfg.copy(); c0.left = cfg.left[:i] + list(tok) + cfg.left[i + 1:]
                        out.append(('Ptok%d.last' % (len(tok) - 1), c0))
                        c1 = cfg.copy(); c1.left = cfg.left[:i + 1] + list(tok) + cfg.left[i + 1:]
                        out.append(('Ptok%d' % (len(tok) - 1), c1))
                    return out
                return [(('stuck', None, 'touchL ' + str(ctx)), None)]
        return [(('stuck', None, 'maxmoves ' + str(normalize(cfg))[:200]), None)]
    def advance(self, lab, cfg):
        """run cfg (just after a branch) until its next event; return (lab, cfg at that event, None)."""
        c = cfg.copy()
        for mv in range(self.maxmoves):
            if mv > 0 and is_call(c):
                return (lab, c, None)
            c2 = c.copy()
            r = move(c2)
            if r[0] != 'ok':
                return (lab, c, None)
            c = c2
        return (('stuck', None, 'maxmoves'), None, None)[0]
    def summ_of(self, key):
        return self.summ.get(key, [])
    def is_start(self, cfg):
        return cfg.left and cfg.left[-1] == Ctx('L')

def starts():
    return [Config.parse('L A> 0 1 Ru'), Config.parse('L A> 0 1 1 Ru')]

if __name__ == '__main__':
    summ = [(1, [0, 1, 1, 1, 1]), (2, [1, 0, 1, 0, 1, 0]), (3, [1, 1])]
    E = Explorer(summ, maxnodes=int(sys.argv[1]) if len(sys.argv) > 1 else 3000)
    ok = E.explore(starts())
    from collections import Counter
    print(len(E.nodes), 'nodes', Counter(e[1] for e in E.edges))
    for k, v in sorted(E.exits.items()): print('EXIT', v, k)
    for e in E.edges:
        if e[1] == 'stuck': print('STUCK', e[2][:200])

def exits_to_summ(exits_struct):
    out = []
    seen = set()
    for (s, right) in exits_struct:
        pre = []; tail = 'Z'
        for t in right:
            if isinstance(t, Ctx) and t.name in ('Ru', 'Zu'):
                tail = 'U'; break
            if isinstance(t, Ctx) and t.name == 'R':
                tail = 'R'; break
            if isinstance(t, Blank):
                tail = 'B'; break
            if isinstance(t, (Ctx, Blank)): break
            pre.append(t)
        key = (s, str(pre), tail)
        if key in seen: continue
        seen.add(key); out.append((s, pre, tail))
    return out

def child_key_rem(cfg):
    """the child's start L A> (right side), normalized, with the tail marked untouched (Ru/Zu); and the caller's
    remainder that the marker stands for (None when the key ends in 0^inf)."""
    r = canon(list(cfg.right))
    kept, rest = cut_right(r)
    if rest:
        right = kept + [Ctx('Ru' if aligned(rest) else 'Zu')]
    elif r and isinstance(r[-1], Ctx) and r[-1].name in UNTOUCHED:
        right = r[:-1] + [Ctx(UNTOUCHED[r[-1].name])]; rest = [r[-1]]
    else:
        right = r; rest = None
    NOCUT.on = True
    try:
        c = normalize(Config([Ctx('L')], 0, right))
        if SHAPEW and int(os.environ.get('KEYW', '1')): c = KEYTAB.lookup(c, fresh, renorm)
    finally:
        NOCUT.on = False
    return str(c), rest
SPLITK = int(os.environ.get('SPLITK', '0'))
SPLITV = int(os.environ.get('SPLITV', '2'))
def call_splits(cfg):
    """the caller configuration with the first SPLITV variables of the child's key part set to 0..SPLITK-1 or
    v + SPLITK (so that child summaries are taken per small value)."""
    if not SPLITK: return [cfg]
    kept, rest = cut_right(canon(list(cfg.right)))
    vs = []
    for t in kept:
        if isinstance(t, Rep):
            for v in sorted(t.n.c):
                if v not in vs: vs.append(v)
    out = [cfg]
    # expand a trailing R of the key part into explicit blocks (RSPLIT of them)
    for _ in range(int(os.environ.get('RSPLIT', '0'))):
        nxt = []
        for c in out:
            r = canon(list(c.right))
            kept, rest = cut_right(r)
            if rest or not r or not (isinstance(r[-1], Ctx) and r[-1].name in ('R', 'Ru')):
                nxt.append(c); continue
            ctx = r[-1]; base = r[:-1]
            c0 = c.copy(); c0.right = base + [Blank()]; nxt.append(c0)
            for j in range(SPLITK):
                cj = c.copy(); cj.right = base + [0] + [1] * j + [ctx]; nxt.append(cj)
            cv = c.copy(); cv.right = base + [0, Rep((1,), Lin(fresh('r')) + SPLITK), ctx]; nxt.append(cv)
        out = nxt
    for v in vs[:SPLITV]:
        nxt = []
        for c in out:
            for j in range(SPLITK): nxt.append(subst(c, v, Lin(j)))
            nxt.append(subst(c, v, Lin(v) + SPLITK))
        out = nxt
    return out
def child_key(cfg):
    return child_key_rem(cfg)[0]

ROOT = 'L 0 1 0 1 0 1 0 1 B> 1 1 R'
def explore_root(summ, maxnodes):
    global ROOTWALL
    ROOTWALL = True
    E = Explorer(summ, maxnodes=maxnodes, maxmoves=3000)
    E.is_start = lambda cfg: False
    ok = E.explore([Config.parse(ROOT)])
    ROOTWALL = False
    return ok, E

def solve(maxnodes=6000, maxiter=30, verbose=True, root=False):
    """summaries for every child start reached, to a fixpoint.  Returns (summ, explorers by key)."""
    summ = {}
    keys = [str(normalize(c)) for c in starts()]
    for k in keys: summ[k] = []
    for it in range(maxiter):
        changed = False; ex = {}
        for k in list(summ):
            E = Explorer(summ, maxnodes=maxnodes, maxmoves=3000)
            ok = E.explore([Config.parse(k)])
            if not ok: print('too many nodes at', k); return None
            ex[k] = E
            new = exits_to_summ(E.exstruct)
            if sorted(map(str, new)) != sorted(map(str, summ[k])):
                summ[k] = new; changed = True
            for c in E.calls:
                if c not in summ: summ[c] = []; changed = True
        if root:
            ok, E = (explore_rootfull if root == 'full' else explore_root)(summ, maxnodes)
            ex['ROOT'] = E
            for c in E.calls:
                if c not in summ: summ[c] = []; changed = True
        if verbose: print('iter', it, len(summ), 'start keys', sum(len(E.nodes) for E in ex.values()), 'nodes')
        if not changed: return summ, ex
    return None

ROOTFULL = '0^inf 1 1 (01)^n 0 1 0 1 0 1 0 1 B> 1 1 R'
def explore_rootfull(summ, maxnodes):
    global PSSTOP
    PSSTOP = True
    E = Explorer(summ, maxnodes=maxnodes, maxmoves=3000)
    E.is_start = lambda cfg: False
    ok = E.explore([Config.parse(ROOTFULL)])
    PSSTOP = False
    return ok, E
