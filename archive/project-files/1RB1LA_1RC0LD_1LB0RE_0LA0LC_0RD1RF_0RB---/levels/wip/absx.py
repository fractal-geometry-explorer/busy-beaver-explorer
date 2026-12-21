"""Abstract exploration of the nested counter's snapshots (over-approximation).

Abstract snapshot: (anch, W, mid, E)
  anch: False = an unknown frozen tape F on the left (any sequence of elements of C after a bottom of BOT),
        True  = W starts at the left end of the tape.
  W:    the wall window, items alternating run, object, run, ..., run   (object in 'D','0','1')
  mid:  True = a nonempty list of active defects  D (t^x D)*  with every x in RACT
  E:    the end: [run] (the reservoir) when mid, else []  (then W's last run is the reservoir)
Runs: ('x', k) exact 0 <= k < B, or ('b',) for any value >= B.
"""
import sys, collections, itertools, time
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import Config, Ctx, Rep, Blank, Lin, run, STATES, TouchContext, NeedSplit, Halted
from bbtools.machine import Machine

M = Machine.parse("1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---")
DST, EST = STATES.index("D"), STATES.index("E")
DC = [0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0]
TI = (0, 1, 0)
B = int(sys.argv[1]) if len(sys.argv) > 1 else 24
BIG = ('b',)


class Problem(Exception):
    pass


def X(k):
    return ('x', k) if k < B else BIG


# ------------------------------------------------------------------ abstract <-> tokens
class VarGen:
    def __init__(s): s.n = 0

    def big(s):
        s.n += 1
        return Lin('v%d' % s.n) + B


def toks(items, vg):
    out = []
    for i, it in enumerate(items):
        if i % 2 == 0:
            if it == BIG:
                out.append(Rep((1, 1, 0), vg.big()))
            elif it[1] > 0:
                out.append(Rep((1, 1, 0), Lin(it[1])))
        elif it == 'D':
            out += DC
        else:
            out.append(int(it))
    return out


def count_options(n):
    """n: Lin -> list of (abstract run, substitution or None)."""
    if n.is_const():
        return [X(n.k)]
    vs = n.vars()
    if len(vs) != 1 or list(n.c.values())[0] != 1:
        raise Problem("count %s" % n)
    k = n.k
    if k >= B:
        return [BIG]
    if k < 0:
        raise Problem("negative count %s" % n)
    return [('x', j) for j in range(k, B)] + [BIG]


def elems(tokens):
    """symtm tokens (no contexts) -> list of options, each a list of elements ('r', run) / ('c', bit)."""
    seqs = [[]]
    for t in tokens:
        if isinstance(t, int):
            for s in seqs:
                s.append(('c', t))
        elif isinstance(t, Rep):
            w = t.word
            if t.n.is_const():
                for s in seqs:
                    s.extend(('c', b) for b in w * t.n.k)
                continue
            if w != (1, 1, 0):
                # rotations of 110 with a symbolic count: re-bracket as cells + run
                for rot, pre in (((1, 0, 1), (1,)), ((0, 1, 1), (0, 1, 1))):
                    pass
                raise Problem("symbolic repeat of %s" % (w,))
            opts = count_options(t.n)
            new = []
            for s in seqs:
                for o in opts:
                    new.append(s + [('r', o)])
            seqs = new
        else:
            raise Problem("token %r" % (t,))
    return seqs


def parse(el):
    """elements -> items (alternating run, object, ..., run).  Cells are grouped into t greedily from the left."""
    # first: cells -> runs of t greedily, runs merged
    out = []          # list of ('r', run) / ('c', bit)
    i = 0
    while i < len(el):
        e = el[i]
        if e[0] == 'c' and i + 2 < len(el) and el[i][1] == 1 and el[i + 1] == ('c', 1) and el[i + 2] == ('c', 0):
            e = ('r', ('x', 1)); i += 3
        else:
            i += 1
        if e[0] == 'r' and out and out[-1][0] == 'r':
            a, b = out[-1][1], e[1]
            out[-1] = ('r', BIG if (a == BIG or b == BIG) else X(a[1] + b[1]))
        else:
            out.append(e)
    # objects: D = 0 t^2 1 0 1 0
    items = []
    j = 0
    while j < len(out):
        e = out[j]
        if e[0] == 'r':
            if items and not isinstance(items[-1], str):
                raise Problem("two runs")
            items.append(e[1]); j += 1; continue
        if (e == ('c', 0) and j + 5 < len(out) and out[j + 1] == ('r', ('x', 2)) and out[j + 2] == ('c', 1)
                and out[j + 3] == ('c', 0) and out[j + 4] == ('c', 1) and out[j + 5] == ('c', 0)):
            obj = 'D'; j += 6
        else:
            obj = str(e[1]); j += 1
        if not items or isinstance(items[-1], str):
            items.append(('x', 0))
        items.append(obj)
    if not items or isinstance(items[-1], str):
        items.append(('x', 0))
    return items


# ------------------------------------------------------------------ the round engine (symbolic)
def split_two_ti(right):
    if not right or right[0] != 1:
        raise Problem("no carried 1: %s" % right)
    r = list(right[1:]); need = 2
    while need:
        if not r:
            raise Problem("short end")
        t = r.pop(0)
        if isinstance(t, Rep) and t.word == TI:
            if t.n.surely_ge(need):
                rest = t.n - need
                if not rest.is_zero():
                    r.insert(0, Rep(TI, rest))
                need = 0
            elif t.n.is_const():
                need -= t.n.k
            else:
                raise Problem("tI count")
        elif isinstance(t, int):
            r.insert(0, t); cells = [r.pop(0) for _ in range(3)]
            if tuple(cells) != TI:
                raise Problem("not tI")
            need -= 1
        else:
            raise Problem("not tI")
    return r


def gadget(Gt):
    c = Config(Gt, DST, [1, Ctx("R")])
    fin = run(M, c, lambda c: (not c.steps.is_zero()) and c.right == [Ctx("R")], max_moves=100000)
    if fin.state != DST or fin.left[-1] != 0:
        raise Problem("gadget end %s" % fin)
    return fin.left[:-1]


def mid_round(Gt, Et):
    G = Gt; k = 0
    cfg = Config([Ctx("Y0")] + Et, EST, [Blank()])
    while True:
        cur = "Y%d" % k
        stop = lambda c: (not c.steps.is_zero()) and (c.left == [Ctx(cur)] or (c.state == EST and c.right == [Blank()]))
        fin = run(M, cfg, stop, max_moves=100000)
        if fin.left != [Ctx(cur)]:
            return G, fin.left[1:]
        if fin.state != DST:
            raise Problem("enter state")
        R1 = split_two_ti(fin.right)
        G = gadget(G) + [Rep((1, 1, 0), Lin(2))]
        k += 1
        cfg = Config([Ctx("Y%d" % k), 0], DST, R1)
        if k > 4:
            raise Problem("too many sweeps")


def local_round(Gt):
    c = Config(Gt, EST, [Blank()])
    fin = run(M, c, lambda c: (not c.steps.is_zero()) and c.state == EST and c.right == [Blank()], max_moves=200000)
    return fin.left


# ------------------------------------------------------------------ explorer
C = set()        # frozen elements: tuples of items [run, obj, ..., obj]
BOT = set()      # anchored bottoms: tuples of items [run, obj, ..., obj] starting at the left end
RACT = set()     # runs of active units
states = {}      # state -> info
touchers = set() # states that need L expanded
work = collections.deque()
edges = collections.Counter()
log = []


def trim(s):
    anch, W, mid, E = s
    W = list(W)
    # wall index
    cells = [i for i in range(1, len(W), 2) if W[i] in ('0', '1')]
    if not cells:
        return s
    w = cells[-1]
    while True:
        best = None
        pool = BOT if anch else C
        for c in pool:
            k = len(c)
            if k <= w - 1 and tuple(W[:k]) == c and (best is None or k > len(best)):
                best = c
        if best is None:
            break
        W = W[len(best):]; w -= len(best); anch = False
    return (anch, tuple(W), mid, E)


def canon_state(s):
    anch, W, mid, E = s
    cells = [i for i in range(1, len(W), 2) if W[i] in ('0', '1')]
    if not cells:
        return s
    # the wall cluster: leftmost object j such that all runs between j and the wall are small
    w = cells[-1]
    j = w
    while j - 2 >= 1 and W[j - 1] != BIG:
        j -= 2
    # W[j-1] is the run left of the cluster; cut before it if it is big and something is left of it
    cut = j - 1
    if cut >= 2 and W[cut] == BIG and (anch or W[0] == BIG):
        P = W[:cut]
        freeze(anch, P)
        return (False, W[cut:], mid, E)
    return s


def add_state(s, why):
    s = canon_state(s)
    if not s[0] and s[1][0] != BIG:
        # the run left of the window is small: the element to its left must be known
        if s not in states:
            states[s] = why
            touchers.add(s)
            expand(s)
        return
    if s not in states:
        states[s] = why
        work.append(s)


def resplit(anch, items_with_m):
    """items possibly containing 'M' (= D (t D)*) -> list of abstract states (also records C/BOT/RACT growth)."""
    it = list(items_with_m)
    objs = [i for i in range(1, len(it), 2)]
    cells = [i for i in objs if it[i] in ('0', '1')]
    if not cells:
        if not anch:
            raise Problem("no cell: %s" % (it,))
        w = -1
    else:
        w = cells[-1]
    # right of the wall: run, then D/M units, then reservoir
    right = it[w + 1:]
    ds = [i for i in range(1, len(right), 2)]
    hasm = bool(ds)
    for i in ds:
        if right[i] not in ('D', 'M'):
            raise Problem("object right of wall")
    # runs between consecutive D/M must be >= 2: they become active units
    for a, b in zip(ds, ds[1:]):
        r = right[a + 1]
        if r != BIG and r[1] < 2:
            raise Problem("small active run %s" % (right,))
        if r not in RACT: RACT_WHY[r] = list(items_with_m)
        RACT.add(r)
    W = tuple(it[:w + 2])
    E = (right[-1],) if hasm else ()
    # if the wall moved right of an M (birth), freeze everything left of the new wall's left object cluster
    m_left = [i for i in range(1, w, 2) if it[i] == 'M']
    if m_left:
        j = m_left[-1]
        P = list(it[:j]) + ['D']
        newW = tuple(it[j + 1:w + 2])
        freeze(anch, tuple(P))
        add_unit_elems()
        return [(False, newW, hasm, E)]
    return [(anch, W, hasm, E)]


def pieces_at_big(P):
    """cut P (run, obj, ..., obj) before every big run that follows an object"""
    out = []; cur = []
    for i, x in enumerate(P):
        if i % 2 == 0 and x == BIG and cur:
            out.append(tuple(cur)); cur = []
        cur.append(x)
    out.append(tuple(cur))
    return out


def freeze(anch, P):
    ps = pieces_at_big(tuple(P))
    if anch:
        freeze0(True, ps[0]); ps = ps[1:]
    for p in ps:
        freeze0(False, p)


class NeedLeft(Exception):
    pass


def freeze0(anch, P):
    if not anch and P[0] != BIG:
        raise NeedLeft()
    if anch:
        BOT.add(P)
    else:
        C.add(P)


def add_unit_elems():
    for r in list(RACT):
        C.add((r, 'D'))


RACT_WHY = {}


def successors(s):
    anch, W, mid, E = s
    ctx = [Blank()] if anch else [Ctx("L")]
    if not mid:
        vg = VarGen()
        return convert(anch, local_round(ctx + toks(list(W), vg)), None, False)
    vg = VarGen()
    try:
        Gk, endt = mid_round(ctx + toks(list(W), vg), toks(list(E), vg))
        return convert(anch, Gk, endt, True)
    except Problem as e:
        first = e
    # the end needs the last active unit: mid = D, or mid = mid' t^x D
    res = []
    vg = VarGen()
    res += convert(anch, local_round(ctx + toks(list(W) + ['D'] + list(E), vg)), None, False)
    for x in sorted(RACT, key=str):
        vg = VarGen()
        Gk, endt = mid_round(ctx + toks(list(W), vg), toks([x, 'D'] + list(E), vg))
        res += convert(anch, Gk, endt, True)
    return res


def convert(anch, Gk, endt, keepm):
    assert isinstance(Gk[0], (Ctx, Blank))
    G = Gk[1:]
    out = []
    eg = elems(G)
    ee = elems(endt) if keepm else [[]]
    for a in eg:
        for b in ee:
            items = parse(a)
            if keepm:
                items = items + ['M'] + parse(b) if b else items + ['M', ('x', 0)]
            out.extend(resplit(anch, items))
    return out


def explore(init, tlimit=600, maxstates=50000):
    t0 = time.time()
    it = 0
    while True:
        it += 1
        sizes = (len(C), len(BOT), len(RACT))
        states.clear(); touchers.clear(); expanded.clear(); edges.clear(); log.clear()
        for s in init:
            add_state(s, None)
        while work:
            s = work.popleft()
            try:
                succ = successors(s)
            except (TouchContext, NeedLeft) as e:
                if isinstance(e, TouchContext) and str(e) != 'L':
                    log.append(("PROBLEM", s, "touch " + str(e))); continue
                if s[0]:
                    log.append(("PROBLEM", s, "needleft anchored")); continue
                touchers.add(s)
                expand(s)
                continue
            except Halted as e:
                log.append(("HALT", s, str(e)))
                continue
            except (Problem, NeedSplit, RuntimeError, AssertionError) as e:
                log.append(("PROBLEM", s, repr(e)))
                continue
            for t in succ:
                edges[(s, t)] += 1
                add_state(t, s)
            if len(states) > maxstates or time.time() - t0 > tlimit:
                print("limit", len(states), flush=True); return False
        # touchers saw only the elements known when they were expanded
        changed = True
        while changed:
            changed = False
            for s in list(touchers):
                n0 = len(states)
                expand(s)
                if len(states) > n0:
                    changed = True
            while work:
                s = work.popleft()
                try:
                    succ = successors(s)
                except (TouchContext, NeedLeft) as e:
                    if isinstance(e, TouchContext) and str(e) != 'L':
                        log.append(("PROBLEM", s, "touch " + str(e))); continue
                    if s[0]:
                        log.append(("PROBLEM", s, "needleft anchored")); continue
                    touchers.add(s); expand(s); changed = True; continue
                except Halted as e:
                    log.append(("HALT", s, str(e))); continue
                except (Problem, NeedSplit, RuntimeError, AssertionError) as e:
                    log.append(("PROBLEM", s, repr(e))); continue
                for t in succ:
                    edges[(s, t)] += 1
                    add_state(t, s)
                if len(states) > maxstates or time.time() - t0 > tlimit:
                    print("limit", len(states), flush=True); return False
        print("iteration %d: %d states, C %d, BOT %d, RACT %d, problems %d, %.0fs" % (
            it, len(states), len(C), len(BOT), len(RACT), len(log), time.time() - t0), flush=True)
        if log:
            kinds = collections.Counter((k, v[:50]) for k, s, v in log)
            for (k, v), n in kinds.most_common(8): print("   ", n, k, v)
            for k, s, v in log[:6]:
                print("   ", k, fmt(s), v[:150])
                t = s; chain = []
                while t is not None and len(chain) < 12:
                    chain.append(fmt(t)); t = states.get(t)
                for c in chain[1:]: print("        <-", c)
            return False
        if (len(C), len(BOT), len(RACT)) == sizes:
            return True


expanded = collections.defaultdict(set)


def expand(s):
    anch, W, mid, E = s
    assert not anch
    for c in list(C):
        if ('C', c) in expanded[s]:
            continue
        expanded[s].add(('C', c))
        add_state((False, tuple(c) + W[1:] if False else join(c, W), mid, E), s)
    for b in list(BOT):
        if ('B', b) in expanded[s]:
            continue
        expanded[s].add(('B', b))
        add_state((True, join(b, W), mid, E), s)


def join(c, W):
    # c ends with an object, W starts with a run
    return tuple(c) + tuple(W)


def fmt(s):
    anch, W, mid, E = s
    def r(x): return 't+' if x == BIG else ('t%d' % x[1])
    w = " ".join(r(x) if i % 2 == 0 else x for i, x in enumerate(W))
    return ("0^inf " if anch else "L ") + w + (" | M | " + " ".join(r(x) for x in E) if mid else "")


def init_from_run(rounds):
    sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/py/levels')
    import levelsim as LS
    sys.path.insert(0, '/tmp/mg')
    from classify2 import norm
    got = []
    def lg(r, st, g):
        if r in rounds: got.append(norm(g))
    LS.run(1e300, maxrounds=max(rounds), log=lg)
    out = []
    for it in got:
        items = [X(x[1]) if x[0] == 't' else (x[0] if x[0] == 'D' else x[1]) for x in it]
        out += resplit(True, items)
    return out


if __name__ == "__main__":
    init = init_from_run(set(int(x) for x in sys.argv[2].split(",")))
    for s in init: print("init", fmt(s))
    ok = explore(init, tlimit=float(sys.argv[3]) if len(sys.argv) > 3 else 600)
    print("closed" if ok else "not closed", len(states), "states")
    print("C:"); [print("  ", " ".join(('t+' if x == BIG else 't%d' % x[1]) if i % 2 == 0 else x for i, x in enumerate(c))) for c in sorted(C, key=str)]
    print("BOT:"); [print("  ", " ".join(('t+' if x == BIG else 't%d' % x[1]) if i % 2 == 0 else x for i, x in enumerate(c))) for c in sorted(BOT, key=str)]
    print("RACT:", sorted(RACT, key=str))
    kinds = collections.Counter((k, v[:60]) for k, s, v in log)
    for (k, v), n in kinds.most_common(40): print(n, k, v)
    for k, s, v in log[:30]: print(k, fmt(s), v[:200])

def dump():
    for s in sorted(states, key=fmt): print(fmt(s))
