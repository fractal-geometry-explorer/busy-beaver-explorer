"""Front moves of an overflow excursion, with symbolic runs (Z6)^n and (01)^n in the old tape.  See explore.py."""
import sys, collections, itertools
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
sys.path.insert(0, '/mnt/project-files/counter-of-counters-89727/front')
from explore import T, step, stop, B, C, E, S, m, Config, Ctx, Blank, Rep, pg, fmt
from bbtools.symtm import TouchContext, NeedSplit, Halted, Lin

Z6 = (0, 1, 0, 0, 1, 0); P01 = (0, 1)
# runs are entered only through symbolic repeats: drop the cell transitions that start a run
for a, b in [('T4', 'T5'), ('T4', 'Z1'), ('Zend', 'Z1'), ('Q0', 'Z1'), ('B1', 'BZ1')]:
    T[a]['0'].discard(b)
RUNSTART = {Z6: collections.defaultdict(set), P01: collections.defaultdict(set)}
for a, b in {'T4': 'Z1', 'Zend': 'Z1', 'Q0': 'Z1', 'B1': 'BZ1'}.items(): RUNSTART[Z6][a].add(b)
RUNSTART[P01]['T4'].add('T5')

def stepw(ss, w):
    for ch in w: ss = step(ss, str(ch))
    return ss

def rep_closure(ss, w):
    starts = frozenset(x for s in ss for x in RUNSTART[w].get(s, ()))
    if not starts: return frozenset()
    acc = set(); cur = stepw(starts, w[1:])
    while cur and not cur <= acc:
        acc |= cur; cur = stepw(frozenset(s2 for x in cur for s2 in RUNSTART[w].get(x, ())), w[1:])
    return frozenset(acc)

fresh = itertools.count()

def subst(u, v, val):
    out = []
    for x in u:
        if isinstance(x, Rep) and v in x.n.c:
            a = x.n.c[v]; n = Lin(x.n.k, {k: b for k, b in x.n.c.items() if k != v}) + a * val
            out.append(Rep(x.word, n))
        else: out.append(x)
    return tuple(out)

def key(u):
    names = {}
    out = []
    for x in u:
        if isinstance(x, Rep):
            c = tuple(sorted((names.setdefault(v, 'v%d' % len(names)), a) for v, a in x.n.c.items()))
            out.append((''.join(map(str, x.word)), c, x.n.k))
        elif isinstance(x, Blank): out.append('_')
        else: out.append(x)
    return tuple(out)

def left_items(kind):
    if kind[0] == 'RA': return [Ctx('L'), 1, 1, 0, 1, 0], C
    _, P, ctx = kind
    return ([Ctx('L'), 1, 1] if ctx == 'ctx' else [Blank()]) + [0, 1] * P + [1, 1, 1], E

def stop2(c):
    if c.state != B or c.steps.is_zero(): return False
    r = c.right
    if not (len(r) >= 3 and all(isinstance(x, int) for x in r[:3]) and r[:3] == [0, 0, 1]): return False
    return left_ok(c.left) is not None

def left_ok(l):
    """the new groups left of the head: returns (items after the context's '11', blank?) if they read as groups"""
    if isinstance(l[0], Blank):
        it = l[1:]
        while it and it[0] == 0: it = it[1:]
        return it, True
    it = l[1:]
    if len(it) >= 2 and it[0] == 1 and it[1] == 1: return it[2:], False
    return None

def nearest(it):
    """nearest group (p, q) of the item list, if its cells are concrete; None if unknown"""
    cells = []
    for x in reversed(it):
        if isinstance(x, int): cells.append(x)
        else: return None
        s = ''.join(map(str, reversed(cells)))
        # a complete nearest group: (01)^p (11)^q preceded by '11' or start
    s = ''.join(map(str, it))
    if len(s) % 2: s = '0' + s
    g = pg(s) if s else []
    if g is None: return 'bad'
    return g

def run_move(kind, u, ss, depth=0, last=None):
    left, st = left_items(kind)
    c = Config(left, st, list(u) + [Ctx('R')] if not (u and isinstance(u[-1], Blank)) else list(u))
    try:
        S.run(m, c, stop2, max_moves=100000, rotate=True)
    except NeedSplit as e:
        r = e.args[0]; v = next(iter(r.n.c))
        return run_move(kind, subst(u, v, Lin(0)), ss, depth + 1) + \
               run_move(kind, subst(u, v, Lin('s%d' % next(fresh)) + 1), ss, depth + 1)
    except TouchContext as e:
        if str(e) == 'R' and depth < 30:
            out = []
            for ch in '01':
                ss2 = step(ss, ch)
                if ss2: out += run_move(kind, u + (int(ch),), ss2, depth + 1)
            if step(ss, '_'): out += run_move(kind, u + (Blank(),), frozenset(['END']), depth + 1)
            lastw = u[-1].word if u and isinstance(u[-1], Rep) else None
            for w in (Z6, P01):
                if w != lastw:
                    ss2 = rep_closure(ss, w)
                    if ss2: out += run_move(kind, u + (Rep(w, Lin('r%d' % next(fresh)) + 1),), ss2, depth + 1)
            return out
        return [(kind, u, ss, ('err', 'touch %s' % e))]
    except Halted:
        return [(kind, u, ss, ('halt',))]
    except Exception as e:
        return [(kind, u, ss, ('err', '%s %s' % (type(e).__name__, e)))]
    it, blankleft = left_ok(c.left)
    r = c.right[3:]
    if r and isinstance(r[-1], Ctx): r = r[:-1]
    return [(kind, u, ss, ('ok', it, blankleft, tuple(r)))]

def concretize(it, val):
    out = []
    for x in it:
        if isinstance(x, Rep):
            n = x.n.k + sum(a * val[v] for v, a in x.n.c.items())
            out += list(x.word) * n
        else: out.append(x)
    return out

def next_kinds(it, blankleft, kind):
    vs = sorted({v for x in it if isinstance(x, Rep) for v in x.n.c})
    ks = set()
    for vals in itertools.product([0, 1, 2], repeat=len(vs)):
        cells = concretize(it, dict(zip(vs, vals)))
        s = ''.join(map(str, cells))
        if len(s) % 2: s = '0' + s
        g = pg(s) if s else []
        if g is None: return None
        ctx = not blankleft
        if any(q < 1 or p < 1 for p, q in g): return None
        if any(p < 2 for p, q in (g[1:] if blankleft else g)): return None
        if g:
            p, q = g[-1]
            if q == 1 and p >= 2:
                ks.add(('EE', p + 1, 'ctx' if (len(g) > 1 or ctx) else 'blank'))
            else:
                ks.add(('RA',)); ks.add(('OVF',))
        else:
            ks.add(('RA',)); ks.add(('OVF',)); ks.add(('EE', 3, 'ctx'))
    return ks

NEST = {}   # key(u) -> (u, set of NFA states after u)

EPS = collections.defaultdict(set)   # node -> states it also behaves as (epsilon)

def variants(u):
    out = [[]]
    for x in u:
        if isinstance(x, Rep):
            base = list(x.word) * x.n.k
            if x.n.c:
                out = [o + base for o in out] + [o + base + [('REP', x.word)] for o in out]
            else:
                out = [o + base for o in out]
        else:
            out = [o + [x] for o in out]
    return out

def add_chain(name, u, after):
    for vi, items in enumerate(variants(u)):
        cur = ['S', 'Zend']
        for i, x in enumerate(items):
            node = '%s.%d.%d' % (name, vi, i)
            if isinstance(x, Blank):
                for p in cur: T[p]['_'].add('END')
                cur = None; break
            if isinstance(x, tuple):
                w = x[1]
                nodes = ['%s.r%d' % (node, t) for t in range(len(w))]
                for p in cur: RUNSTART[w][p].add(nodes[1] if len(w) > 1 else nodes[0])
                for t in range(1, len(w) - 1): T[nodes[t]][str(w[t + 1])].add(nodes[t + 1])
                end = nodes[-1]
                RUNSTART[w][end].add(nodes[1])
                cur = [end]
            else:
                for p in cur: T[p][str(x)].add(node)
                cur = [node]
        if cur is not None:
            for p in cur: EPS[p] |= set(after)
    # epsilon closure by copying, to a fixpoint
    changed = True
    while changed:
        changed = False
        for p, tgts in list(EPS.items()):
            for a in list(tgts):
                for ch, ts in list(T[a].items()):
                    if not ts <= T[p][ch]: T[p][ch] |= ts; changed = True
                for w in (Z6, P01):
                    if not RUNSTART[w].get(a, set()) <= RUNSTART[w][p]: RUNSTART[w][p] |= RUNSTART[w].get(a, set()); changed = True
                for b in EPS.get(a, ()):
                    if b not in tgts: tgts.add(b); changed = True

def explore(starts, maxstates):
    seen = {}; edges = []; bad = []
    todo = list(starts)
    while todo and len(seen) < maxstates:
        kind, u, ss = todo.pop()
        k0 = (kind, key(u), ss)
        if k0 in seen: continue
        if kind == ('OVF',):
            seen[k0] = 'ovf'
            ku = key(u)
            old = NEST.get(ku, (u, frozenset()))[1]
            NEST[ku] = (u, old | ss)
            continue
        res = run_move(kind, u, ss)
        if len(seen) % 10 == 0: print(" ", len(seen), kind, key(u)[:8], len(res), file=sys.stderr, flush=True)
        seen[k0] = len(res)
        for kd, uu, ss2, r in res:
            if r[0] != 'ok': bad.append((kd, key(uu), r)); continue
            _, it, blankleft, uo = r
            ks = next_kinds(it, blankleft, kd)
            if ks is None: bad.append((kd, key(uu), ('bad-groups', [str(x) for x in it]))); continue
            ssn = frozenset(['END']) if (uo and isinstance(uo[-1], Blank)) else ss2
            for k in ks:
                n = (k, uo, ssn)
                edges.append(((kd, key(uu)), [str(x) for x in it], (k, key(uo))))
                if (k, key(uo), ssn) not in seen: todo.append(n)
    return seen, edges, bad

STARTS = [(('EE', 1, 'blank'), (0, 0, 1, 0, 1, Rep(Z6, Lin('n') + 1)), frozenset(['Zend'])),
          (('EE', 1, 'blank'), (0, 0, 1, 0, 1), frozenset(['S']))]

if __name__ == '__main__':
    rounds = 0
    while True:
        rounds += 1
        nn = {k: v[1] for k, v in NEST.items()}
        for k, (u, after) in NEST.items(): add_chain('N%d' % abs(hash(k)), u, after)
        seen, edges, bad = explore(STARTS, int(sys.argv[1]))
        print('round', rounds, 'states', len(seen), 'nested words', len(NEST), file=sys.stderr, flush=True)
        if {k: v[1] for k, v in NEST.items()} == nn or rounds > 6: break
    print('states', len(seen), 'edges', len(edges), 'bad', len(bad))
    for b in bad[:15]: print('BAD', b)
    print('kinds', collections.Counter(k[0] for k in seen))
    print('u lengths', sorted(collections.Counter(len(k[1]) for k in seen).items()))
