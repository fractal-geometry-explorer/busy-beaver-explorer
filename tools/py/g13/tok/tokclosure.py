"""Token-level closure for the hole-wandering machine 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA (and its twin).

State at an E-stop (E on a 0 with a 1 to its right):  [BOT|S] t1 t2 ... tk  E> 0 1^b1 0 1^b2 ... 0^inf
tokens: ('P', a) a run of a pairs '1 0', or a single cell 0 / 1 (marks, seams, the trailing 1).
Numbers a, b are abstract: ('e', v) exactly v (< T) or ('b', r) some v >= T with v = r mod MOD.
S is an unknown 'valid stack': every separator that is not the top token has a run directly below it of at least 3
pairs (a mark 0) or 2 pairs (a seam 1), except the bottom run (>= 1); no two separators are adjacent, except the
trailing 1 on top.  The closure checks this grammar (J) for every state it makes, so it is an inductive assumption.
Successors come from the symbolic engine bbtools.symtm (every value of the variables, every tape in the context S).

usage (from the repo root):  gcc -O2 -o /tmp/st tools/py/g13/tok/st.c && /tmp/st MACHINE 100000000 > /tmp/a.txt
  RBIG2=1 RMIN=11 T=24 D=14 NEED1=2 NEEDB=3 BFS=1 STOP1=1 python3 tools/py/g13/tok/tokclosure.py A /tmp/a.txt 1e6
env: MOD, T (exact below T, else residue mod MOD), D (tokens kept before the cut into S), NEED0/NEED1/NEEDB (grammar J),
RMIN, RBIG2 (assumed round-start facts: first block >= RMIN, second block >= T), BFS, STOP1, REALF (a longer log, to tag
the states the real run reaches).  Untrusted Python; results in holdouts/1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA/README.md.
"""
import sys, os, math, itertools, collections
_H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(_H, '..', '..')); sys.path.insert(0, os.path.join(_H, '..'))
from bbtools.symtm import Config, run, Machine, NeedSplit, TouchContext, Halted, Rep, Ctx, Blank, Lin
import g13stops
from g13stops import MS, estop

MOD = int(os.environ.get('MOD', '24')); T = int(os.environ.get('T', '10')); D = int(os.environ.get('D', '5'))
KB = int(os.environ.get('KB', '6'))

class Bad(Exception): pass

def base(r):
    v = T + ((r - T) % MOD)
    return v

def absnum(L):
    """abstract values of a linear expression over free naturals"""
    k = L.k; cs = [a for a in L.c.values() if a]
    if any(a < 0 for a in cs): raise Bad(('negative coeff', repr(L)))
    if not cs:
        if k < 0: raise Bad(('negative', repr(L)))
        return [('e', k)] if k < T else [('b', k % MOD)]
    g = 0
    for a in cs: g = math.gcd(g, a)
    out = [('e', v) for v in range(max(k, 0), T) if (v - k) % g == 0]
    gm = math.gcd(g, MOD)
    out += [('b', r) for r in range(MOD) if (r - k) % gm == 0]
    return out

def num_ge(a, n):
    """is abstract a surely >= n (True), surely < n (False)"""
    if a[0] == 'b': return T >= n or None
    return a[1] >= n

class VarGen:
    def __init__(s): s.i = 0
    def new(s): s.i += 1; return 'x%d' % s.i

def sym_count(a, vg):
    if a[0] == 'e': return Lin(a[1])
    return Lin(base(a[1])) + MOD * Lin(vg.new())

def to_config(st):
    bot, L, B = st
    vg = VarGen()
    left = [Blank()] if bot == 'BOT' else [Ctx('S')]
    for t in L:
        if isinstance(t, tuple):
            a = t[1]
            if a[0] == 'e': left += [1, 0] * a[1]
            else: left += [Rep((1, 0), sym_count(a, vg))]
        else: left.append(t)
    right = [0]
    for i, b in enumerate(B):
        if b[0] == 'e': right += [1] * b[1]
        else:
            x = vg.new(); bb = base(b[1])
            right += [1, 1, Rep((1,) * MOD, Lin(x))] + [1] * (bb - 2)
        if i < len(B) - 1: right.append(0)
    right.append(Blank())
    return Config(left, 4, right)

def parse_left(toks):
    """symbolic left tokens -> list of items: ints and ('R', Lin)"""
    items = []
    for t in toks:
        if isinstance(t, int): items.append(t)
        elif isinstance(t, Rep):
            w = t.word
            if len(w) % 2 == 0 and all(w[i] == 1 and w[i + 1] == 0 for i in range(0, len(w), 2)):
                items.append(('R', (len(w) // 2) * t.n))
            elif len(w) % 2 == 0 and all(w[i] == 0 and w[i + 1] == 1 for i in range(0, len(w), 2)):
                if not t.n.surely_ge(1): raise Bad(('01 rep maybe 0', repr(t)))
                items += [0, ('R', (len(w) // 2) * t.n - 1), 1]
            else: raise Bad(('left word', repr(t)))
        else: raise Bad(('left tok', repr(t)))
    # tokenize: pairs 1 0 -> runs; merge runs
    out = []
    for it in items:
        out.append(it)
        changed = True
        while changed:
            changed = False
            if len(out) >= 2 and out[-2] == 1 and out[-1] == 0:
                out[-2:] = [('R', Lin(1))]; changed = True
            elif len(out) >= 2 and isinstance(out[-1], tuple) and isinstance(out[-2], tuple):
                a = out.pop(); out[-1] = ('R', out[-1][1] + a[1]); changed = True
            elif len(out) >= 2 and isinstance(out[-1], tuple) and out[-1][1].is_zero():
                out.pop(); changed = True
            elif len(out) >= 3 and out[-3] == 1 and isinstance(out[-2], tuple) and out[-1] == 0:
                # 1 (10)^n 0 : canonical only if n >= 1
                if not out[-2][1].surely_ge(1): raise Bad(('ambiguous 1 R 0', repr(out[-2][1])))
    # zero runs
    out2 = []
    for it in out:
        if isinstance(it, tuple):
            if it[1].is_zero(): continue
            if not it[1].surely_ge(1): raise Bad(('run maybe 0', repr(it[1])))
        out2.append(it)
    return out2

def parse_right(toks):
    if not toks or toks[0] != 0: raise Bad(('right head', toks[:3]))
    blocks = []; cur = Lin(0)
    for t in toks[1:]:
        if t == 0:
            blocks.append(cur); cur = Lin(0)
        elif t == 1: cur = cur + 1
        elif isinstance(t, Rep) and set(t.word) == {1}: cur = cur + len(t.word) * t.n
        elif isinstance(t, Blank):
            if not cur.is_zero(): blocks.append(cur)
            break
        else: raise Bad(('right tok', repr(t)))
    while blocks and blocks[-1].is_zero(): blocks.pop()
    for b in blocks:
        if b.is_zero(): raise Bad(('zero block',))
    return blocks

def grammar_ok(bot, L):
    """J: every separator that is not the top token has a run of >= 3 (mark) / >= 2 (seam) directly below it
    (the bottom run, next to BOT, only >= 1); no adjacent separators except the trailing 1."""
    n = len(L)
    for i, t in enumerate(L):
        if isinstance(t, tuple):
            if i == 0 and bot != 'BOT' and bot[1] == 'run': return False, ('run on run at S', i)
            continue
        if i == n - 1: continue   # top token
        if i == 0:
            if bot == 'BOT': return False, ('sep at bottom', t)
            if bot[1] == 'sep': return False, ('adjacent seps at S', i)
            continue   # below it is S: S guarantees? -> a sep at the visible bottom: S top must be a run (checked on expansion)
        below = L[i - 1]
        if not isinstance(below, tuple): return False, ('adjacent seps', i)
        need = need_of(t)
        isbottom = (i - 1 == 0 and bot == 'BOT')
        if isbottom: need = max(need, NEEDB)
        a = below[1]
        if a[0] == 'e' and a[1] < need: return False, (('short bottom run' if isbottom else 'short run below sep'), t, a[1], i)
    return True, None

NEED0=int(os.environ.get('NEED0','3')); NEED1=int(os.environ.get('NEED1','4')); NEEDB=int(os.environ.get('NEEDB','5'))
def need_of(sep): return NEED0 if sep == 0 else NEED1
def norm_state(bot, L, B):
    # truncate deep tokens into S, cutting just above a separator that is not the top token
    L = list(L)
    if len(L) > D:
        cut = len(L) - D
        while cut > 0 and isinstance(L[cut], tuple): cut -= 1   # move the cut down to a separator
        if cut > 0:
            sep = L[cut]
            # L[cut] stays visible; everything below goes into S, whose top run lies below this separator
            L = L[cut:]; bot = ('S', 'run', need_of(sep))
    return (bot, tuple(L), tuple(B))

def successors(st):
    cfg = to_config(st)
    try:
        f = run(M, cfg, estop_nz, max_moves=200000, rotate=True)
    except TouchContext as e:
        if 'S' in str(e) or isinstance(e.args[0], Ctx): return expand(st)
        raise Bad(('touch', str(e)))
    except Halted as e:
        raise Bad(('HALT', st))
    except NeedSplit as e:
        raise Bad(('needsplit', str(e), st))
    bot = 'BOT' if isinstance(f.left[0], Blank) else st[0]
    items = parse_left(f.left[1:])
    blocks = parse_right(f.right)
    if len(blocks) > KB: raise Bad(('too many blocks', st))
    # abstract
    Lopts = []
    for it in items:
        if isinstance(it, tuple): Lopts.append([('P', a) for a in absnum(it[1])])
        else: Lopts.append([it])
    Bopts = [absnum(b) for b in blocks]
    out = []
    for Lc in itertools.product(*Lopts):
        for Bc in itertools.product(*Bopts):
            out.append((bot, Lc, Bc))
    return out

def estop_nz(c):
    return estop(c)

def expand(st):
    """the run touched S: add one token below the visible part"""
    bot, L, B = st
    out = []
    def runs(need):
        return [('P', ('e', v)) for v in range(need, T)] + [('P', ('b', r)) for r in range(MOD)]
    if bot[1] == 'run':
        for rt in runs(bot[2]): out.append((('S', 'sep'), (rt,) + L, B))
        for rt in runs(max(NEEDB, bot[2])): out.append(('BOT', (rt,) + L, B))
        return out
    for sep in (0, 1):
        out.append((('S', 'run', need_of(sep)), (sep,) + L, B))
    return out
def expand_old(st):
    bot, L, B = st
    first = L[0] if L else None
    out = []
    def runs(need):
        return [('P', ('e', v)) for v in range(need, T)] + [('P', ('b', r)) for r in range(MOD)]
    toplevel = (len(L) == 1 and L[0] == 1) or not L   # first is the top token
    if first is None:
        # whole L is S: top token of S: a run (then S or BOT below) or trailing 1 or nothing
        out.append(('BOT', (), B))
        for rt in runs(1):
            out.append(('S', (rt,), B)); out.append(('BOT', (rt,), B))
        out.append(('S', (1,), B))
        return out
    if isinstance(first, tuple):
        out.append(('BOT',) + (L, B))
        out.append(('S', (0,) + L, B)); out.append(('S', (1,) + L, B))
        return out
    # first is a separator
    if first == 1 and len(L) == 1:
        # trailing 1: below it a run (>= 0) or a separator
        out.append(('BOT', L, B))
        for rt in runs(1):
            out.append(('S', (rt,) + L, B)); out.append(('BOT', (rt,) + L, B))
        out.append(('S', (0,) + L, B)); out.append(('S', (1,) + L, B))
        return out
    need = 3 if first == 0 else 2
    for rt in runs(need): out.append(('S', (rt,) + L, B))
    for rt in runs(1): out.append(('BOT', (rt,) + L, B))
    return out

def fmt(st):
    bot, L, B = st
    def n(a): return str(a[1]) if a[0] == 'e' else 'B%d' % a[1]
    s = fmtbot(bot) + ' '.join(('P' + n(t[1])) if isinstance(t, tuple) else str(t) for t in L)
    return s + '  E>  ' + ' '.join(n(b) for b in B)

def absreal(Lt, Bt, depth=None):
    """abstract a real stop point (hyb token list, blocks)"""
    def an(v): return ('e', v) if v < T else ('b', v % MOD)
    L = [('P', an(t[1])) if isinstance(t, list) else t for t in Lt]
    return norm_state('BOT', L, [an(b) for b in Bt])
def fmtbot(b): return '|' if b == 'BOT' else ('..%s:' % (b[2] if b[1] == 'run' else 's'))

if __name__ == '__main__':
    mname = sys.argv[1] if len(sys.argv) > 1 else 'A'
    M = Machine.parse(MS[mname])
    if mname == 'B': g13stops.EXCL = True
    lines = open(sys.argv[2]).read().split('\n')
    init = set()
    for line in lines:
        if not line.strip() or line.startswith('HALT'): continue
        Ls, Rs = line.split('|'); t = Ls.split(); n = int(t[0])
        if n < float(sys.argv[3]): continue
        toks = [['P', int(x[1:])] if x[0] == 'P' else int(x) for x in t[2:]]
        init.add(absreal(toks, [int(x) for x in Rs.split()]))
    RMIN = int(os.environ.get('RMIN', '0')); RBIG2 = os.environ.get('RBIG2')
    REAL = set(init)
    if os.environ.get('REALF'):
        for line in open(os.environ['REALF']):
            if not line.strip() or line.startswith('HALT'): continue
            Ls, Rs = line.split('|'); t = Ls.split()
            if int(t[0]) < float(sys.argv[3]): continue
            toks = [['P', int(x[1:])] if x[0] == 'P' else int(x) for x in t[2:]]
            REAL.add(absreal(toks, [int(x) for x in Rs.split()]))
        print('real abstract states', len(REAL))
    print('init', len(init), 'MOD', MOD, 'T', T, 'D', D, flush=True)
    seen = set(init); par = {s: None for s in init}; todo = collections.deque(init) if os.environ.get('BFS') else list(init); viol = collections.Counter(); vex = {}
    k = 0
    while todo:
        s = todo.popleft() if os.environ.get("BFS") else todo.pop(); k += 1
        try: nxt = successors(s)
        except Bad as e:
            print('BAD', e.args[0], 'at', fmt(s))
            x = par.get(s); i = 0
            while x is not None and i < 30: print('   <-', fmt(x)); x = par.get(x); i += 1
            sys.exit(1)
        for t in nxt:
            if RMIN and t[0] == 'BOT' and not t[1] and t[2][0][0] == 'e' and t[2][0][1] < RMIN:
                viol['pruned round start b1 < %d' % RMIN] += 1; continue
            if RBIG2 and t[0] == 'BOT' and not t[1] and len(t[2]) > 1 and t[2][1][0] == 'e':
                viol['pruned round start b2 small'] += 1; continue
            ok, why = grammar_ok(t[0], t[1])
            if not ok:
                viol[why[0]] += 1
                if why[0] not in vex:
                    vex[why[0]] = (t, s)
                    print('VIOLATION', why, fmt(t), 'from', fmt(s))
                    x = s; i = 0
                    while x is not None and i < 400:
                        print('   <-', fmt(x), 'REAL' if x in REAL else ''); x = par.get(x); i += 1
                    if os.environ.get('STOP1') and why[0] != 'short bottom run': sys.exit(3)
                continue
            t = norm_state(*t)
            if t not in seen:
                seen.add(t); par[t] = s; todo.append(t)
        if k % 5000 == 0:
            print(k, len(seen), len(todo), flush=True)
        if k % 100000 == 0:
            dl = collections.Counter(sum(1 for t in x[1] if not isinstance(t, tuple)) for x in todo)
            db = collections.Counter(len(x[2]) for x in todo)
            print('  seps in queue', sorted(dl.items()), 'blocks', sorted(db.items()), flush=True)
            deep = max(todo, key=lambda x: len(x[1])); print('  deepest', fmt(deep), flush=True)
    print('DONE states', len(seen), 'violations', dict(viol))
