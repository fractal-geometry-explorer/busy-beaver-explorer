"""Front moves of overflow excursions of 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA, explored symbolically.

Right of the head: a word u, then R = the rest of the converted old tape, generated chunk by chunk:
  S  (token boundary): token = 0101 -> T4 | tail = (01)^n blank | an unfinished front u_i -> its states (nested)
  T4 (after 0101):     (01)^(n+1) -> T4x | (010010)^(n+1) -> S | 0 (010010)^n 010 -> S
  T4x (after (01)^{>=3}): (010010)^(n+1) -> S | 0 (010010)^n 010 -> S
Frames: RA  = L 11 010 C> u R;  EE(P) = L 11 (01)^P 111 E> u R;  EEb(P) = 0^inf (01)^P 111 E> u R.
Each move runs to the next carry start <groups, 001 u' R, B>.  The next frame after the next pass: EE(p+1) if the
nearest new group is p.1 (p >= 2), else RA, or an overflow (a new excursion whose old tape ends with u' R)."""
import sys, collections, itertools
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
from groups_lean import *
from bbtools.symtm import TouchContext, NeedSplit, Halted, Lin, Rep, Ctx, Blank, Config
from group_pass import groups as pg, fmt

Z6 = (0, 1, 0, 0, 1, 0); P01 = (0, 1)
fresh = itertools.count()
def nv(k=0): return Lin('r%d' % next(fresh)) + k

DEPTH = 10
OVFS = set()
PBIG = 9
NEST = {}   # key(u) -> (u, frozenset of chunk states after u)

def chunks(s):
    if s in ('S', 'Sx'):
        out = [((0, 1, 0, 1), 'T4'), ((Rep(P01, nv()), Blank()), 'END')]
        if s == 'S':
            # an unfinished front of an outer excursion (fixed shapes; not two in a row)
            out += [((0, 1, 0), 'Sx'), ((0,), 'T4x0'), ((0, Rep(Z6, nv(1))), 'Sx'),
                    ((0, 0, 0, 1, 0, Rep(Z6, nv())), 'Sx'), ((0, Rep(P01, nv()), Blank()), 'END')]
        return out
    if s == 'T4x0':   # after a nested '0': the rest of a token after its 0101, any (01)^n first
        return [((Rep(P01, nv(1)),), 'T4x'), ((Rep(Z6, nv(1)),), 'S'), ((0, Rep(Z6, nv()), 0, 1, 0), 'S')]
    if s in ('T4', 'T4x'):
        out = [((Rep(Z6, nv(1)),), 'S'), ((0, Rep(Z6, nv()), 0, 1, 0), 'S')]
        if s == 'T4': out.append(((Rep(P01, nv(1)),), 'T4x'))
        return out
    return []

NEST_FIXED = True

def subst(u, v, val):
    out = []
    for x in u:
        if isinstance(x, Rep) and v in x.n.c:
            a = x.n.c[v]; n = Lin(x.n.k, {k: b for k, b in x.n.c.items() if k != v}) + a * val
            out.append(Rep(x.word, n))
        else: out.append(x)
    return tuple(out)

def key(u):
    names = {}; out = []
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
    mid = [Rep(P01, Lin('Pbig') + PBIG)] if P == 'big' else [0, 1] * P
    return ([Ctx('L'), 1, 1] if ctx == 'ctx' else [Blank()]) + mid + [1, 1, 1], E

def left_ok(l):
    if isinstance(l[0], Blank):
        it = l[1:]
        while it and it[0] == 0: it = it[1:]
        return it, True
    it = l[1:]
    if len(it) >= 2 and it[0] == 1 and it[1] == 1: return it[2:], False
    return None

def stop2(c):
    if c.state != B or c.steps.is_zero(): return False
    r = c.right
    if not (len(r) >= 3 and all(isinstance(x, int) for x in r[:3]) and r[:3] == [0, 0, 1]): return False
    return left_ok(c.left) is not None

def run_move(kind, u, ss, depth=0):
    left, st = left_items(kind)
    blank_end = bool(u) and isinstance(u[-1], Blank)
    c = Config(left, st, list(u) + ([] if blank_end else [Ctx('R')]))
    try:
        S.run(m, c, stop2, max_moves=100000, rotate=True)
    except NeedSplit as e:
        r = e.args[0]; v = next(iter(r.n.c))
        return run_move(kind, subst(u, v, Lin(0)), ss, depth + 1) + run_move(kind, subst(u, v, nv(1)), ss, depth + 1)
    except TouchContext as e:
        if str(e) == 'R' and depth < DEPTH:
            out = []
            for s in ss:
                for ch, tgt in chunks(s):
                    out += run_move(kind, u + ch, frozenset([tgt]), depth + 1)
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
            out += list(x.word) * (x.n.k + sum(a * val[v] for v, a in x.n.c.items()))
        else: out.append(x)
    return out

def next_kinds(it, blankleft):
    vs = sorted({v for x in it if isinstance(x, Rep) for v in x.n.c})
    ks = set()
    for vals in itertools.product([0, 1, 2], repeat=len(vs)):
        s = ''.join(map(str, concretize(it, dict(zip(vs, vals)))))
        if len(s) % 2: s = '0' + s
        g = pg(s) if s else []
        if g is None: return None
        if any(q < 1 or p < 1 for p, q in g): return None
        if any(p < 2 for p, q in (g[1:] if blankleft else g)): return None
        if g:
            p, q = g[-1]
            if q == 1 and p >= 2: ks.add(('EE', p + 1 if p + 1 < PBIG else 'big', 'ctx' if (len(g) > 1 or not blankleft) else 'blank'))
            else: ks.add(('RA',)); ks.add(('OVF',))
        else:
            ks.add(('RA',)); ks.add(('OVF',)); ks.add(('EE', 3, 'ctx'))
    return ks

def is_normal_end(uo):
    """u' = (01)^k blank: the front has reached the blank; this carry start is a normal one (Frame with end k+1)"""
    if not uo or not isinstance(uo[-1], Blank): return False
    w = []
    for x in uo[:-1]:
        if isinstance(x, Rep):
            if x.word != P01: return False
        elif isinstance(x, int): w.append(x)
        else: return False
    # the concrete cells, read with the repeats, must alternate 0 1
    cells = []
    for x in uo[:-1]:
        cells += list(x.word) if isinstance(x, Rep) else [x]
    return all(cells[i] == i % 2 for i in range(len(cells))) and len(cells) % 2 == 0

STARTS = [(('EE', 1, 'blank'), (0, 0, 1, 0, 1, Rep(Z6, Lin('n') + 1)), frozenset(['S'])),
          (('EE', 1, 'blank'), (0, 0, 1, 0, 1), frozenset(['S']))]

def explore(maxstates, verbose=False):
    seen = {}; edges = []; bad = []; todo = list(STARTS)
    while todo and len(seen) < maxstates:
        kind, u, ss = todo.pop()
        k0 = (kind, key(u), ss)
        if k0 in seen: continue
        if kind == ('OVF',):
            seen[k0] = 'ovf'
            OVFS.add((key(u), ss))
            continue
        res = run_move(kind, u, ss)
        seen[k0] = len(res)
        if verbose: print(' ', len(seen), kind, key(u)[:6], sorted(ss), len(res), file=sys.stderr, flush=True)
        for kd, uu, ss2, r in res:
            if r[0] != 'ok': bad.append((kd, key(uu), r)); continue
            _, it, blankleft, uo = r
            ks = next_kinds(it, blankleft)
            if ks is None: bad.append((kd, key(uu), ('bad-groups', [str(x) for x in it]))); continue
            ssn = frozenset(['END']) if (uo and isinstance(uo[-1], Blank)) else ss2
            if is_normal_end(uo):
                edges.append(((kd, key(uu), tuple(sorted(ss2))), tuple(str(x) for x in it), ('NORMAL', key(uo))))
                continue
            for k in ks:
                edges.append(((kd, key(uu), tuple(sorted(ss2))), tuple(str(x) for x in it), (k, key(uo), tuple(sorted(ssn)))))
                if (k, key(uo), ssn) not in seen: todo.append((k, uo, ssn))
    return seen, edges, bad

if __name__ == '__main__':
    seen, edges, bad = explore(int(sys.argv[1]), verbose=len(sys.argv) > 2)
    print('states', len(seen), 'edges', len(edges), 'bad', len(bad))
    for b in bad[:20]: print('BAD', b)
    for o in sorted(OVFS, key=str): print('OVF', o)
    sys.exit()
    while True:
        rounds += 1
        before = {k: v[1] for k, v in NEST.items()}
        seen, edges, bad = explore(int(sys.argv[1]), verbose=len(sys.argv) > 2)
        print('round', rounds, 'states', len(seen), 'edges', len(edges), 'bad', len(bad), 'nested', len(NEST), flush=True)
        if {k: v[1] for k, v in NEST.items()} == before or rounds > 8: break
    for b in bad[:20]: print('BAD', b)
    print('kinds', collections.Counter(k[0] for k in seen))
    for k, (u, a) in NEST.items(): print('NEST', k, sorted(a))
    import pickle
    pickle.dump((list(seen), edges, bad, {k: (key(v[0]), v[1]) for k, v in NEST.items()}), open('/tmp/explore3.pkl', 'wb'))
