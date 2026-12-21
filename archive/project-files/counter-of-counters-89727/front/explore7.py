"""explore2 + a 'no 0000, no 11' product on the old-tape NFA (checked, not assumed), frozen fronts as chains from
token ends, iterated to a fixpoint.  Frame = (kind, u, ss), ss = set of (T state, trailing zeros, last cell)."""
import sys, collections, itertools
sys.path.insert(0, '/mnt/project-files/counter-of-counters-89727/front')
import explore2 as E2
from explore2 import T, Z6, P01, RUNSTART, Rep, Blank, Lin, key, next_kinds, add_chain, NEST
END = ('END', 0, 0)
import os
ZMAX = int(os.environ.get('ZMAX', '3'))
def pstep(ss, c):
    out = set()
    for (t, z, l) in ss:
        if c == '_':
            for t2 in T[t]['_']: out.add(END)
            continue
        if c == '0':
            if z >= ZMAX: continue
            nz, nl = z + 1, 0
        else:
            if l == 1: continue
            nz, nl = 0, 1
        for t2 in T[t][c]: out.add((t2, nz, nl))
    return frozenset(out)
def pstepw(ss, w):
    for ch in w: ss = pstep(ss, str(ch))
    return ss
def prep(ss, w):
    # first letter through RUNSTART (cell transitions into runs were removed from T)
    def first(S):
        out = set()
        for (t, z, l) in S:
            for t2 in RUNSTART.get(w, {}).get(t, ()):
                c = str(w[0])
                if c == '0':
                    if z >= ZMAX: continue
                    out.add((t2, z + 1, 0))
                else:
                    if l == 1: continue
                    out.add((t2, 0, 1))
        return frozenset(out)
    cur = pstepw(first(ss), w[1:]); acc = set()
    while cur and not cur <= acc:
        acc |= cur; cur = pstepw(first(cur), w[1:])
    return frozenset(acc)
for _w in (Z6, P01):
    _d = {k: (v if isinstance(v, set) else {v}) for k, v in RUNSTART[_w].items()}
    RUNSTART[_w] = collections.defaultdict(set, _d)

E2.RUNSTART = RUNSTART
E2.step = pstep; E2.rep_closure = prep
T['ET']['0'].add('E1'); T['ET']['_'].add('END')
W8 = (0, 1, 0, 0, 1, 0, 0, 1)
if os.environ.get('CONVNFA'):
    # exact first-layer old tape (NOTES 02:05 UTC 9 Dec): 00101 (W8 X)* 010010 (01)^e _
    T.clear()
    for _w in list(RUNSTART): RUNSTART[_w] = collections.defaultdict(set)
    RUNSTART[W8] = collections.defaultdict(set)
    def _path(a, word, b, tag):
        cur = a
        for i, ch in enumerate(word):
            nxt = b if i == len(word) - 1 else '%s%d' % (tag, i)
            T[cur][ch].add(nxt); cur = nxt
    # W8 blocks: entered only as a run (RUNSTART), states w0..w7, w7 = block end
    for i in range(7): T['w%d' % i][str(W8[i + 1])].add('w%d' % (i + 1))
    RUNSTART[W8]['S'] = {'w0'}; RUNSTART[W8]['w7'] = {'w0'}
    # after a block: X in {'', 01, 0101, 010101, 010010, 01010010}, then a new block start S
    for j, X in enumerate(['01', '0101', '010101', '010010', '01010010']): _path('w7', X, 'S', 'x%d_' % j)
    # X = '' : w7 behaves like S (copy S edges after they are built)
    # tail: 010010 (01)^e _
    _path('S', '010010', 'tl', 'tz'); T['tl']['_'].add('END')
    T['tl']['0'].add('te'); T['te']['1'].add('tl')
    for _c, _v in list(T['S'].items()): T['w7'][_c] |= set(_v)
    T['ET']['0'].add('te'); T['ET']['_'].add('END'); T['te']['1'].add('ET')
    for _c, _v in list(T['S'].items()): T['S_BASE'][_c] = set(_v)
    RUNSTART[W8]['S_BASE'] = {'w0'}
# token start without chain entries (layer language: a frozen word is never directly followed by another)
for _c, _v in list(T['S'].items()): T['S_BASE'][_c] = set(_v)
for _w in list(RUNSTART):
    if 'S' in RUNSTART[_w]: RUNSTART[_w]['S_BASE'] = set(RUNSTART[_w]['S'])
def split_tail(uo):
    """u . (01)^k _  ->  (u, True): the end of the tape becomes the token state ET"""
    if not uo or not isinstance(uo[-1], Blank): return uo, False
    u = list(uo[:-1])
    while True:
        if len(u) >= 2 and u[-2:] == [0, 1] and all(isinstance(x, int) for x in u[-2:]): u = u[:-2]; continue
        if u and isinstance(u[-1], Rep) and u[-1].word == P01: u = u[:-1]; continue
        break
    return tuple(u), True
for _c, _tg in list(T['S'].items()):
    for _t in _tg:
        if _t not in ('E1', 'END'): T['ST'][_c].add(_t)
for _w in (Z6, P01):
    if 'S' in RUNSTART[_w]: RUNSTART[_w]['ST'] |= RUNSTART[_w]['S']
from explore2 import left_ok, pg, B
def stop3(c):
    if c.state != B or c.steps.is_zero(): return False
    r = c.right
    if not (len(r) >= 3 and all(isinstance(x, int) for x in r[:3]) and r[:3] == [0, 0, 1]): return False
    lo = left_ok(c.left)
    if lo is None: return False
    it, blankleft = lo
    if len(it) >= 2 and isinstance(it[-1], int) and isinstance(it[-2], int) and (it[-2], it[-1]) != (1, 1): return False
    if all(isinstance(x, int) for x in it):
        s = ''.join(map(str, it))
        if blankleft: s = s.lstrip('0')
        if len(s) % 2: s = '0' + s
        if s:
            g = pg(s)
            if g is None or any(q < 1 for p, q in g): return False
    return True
E2.stop2 = stop3
def cells_of(u, k=1):
    out = []
    for x in u:
        if isinstance(x, Rep) and x.n.k > 500: raise ValueError('huge rep %s' % (x,))
        if isinstance(x, Rep): out += list(x.word) * max(x.n.k, k)
        elif isinstance(x, Blank): out.append('_')
        else: out.append(x)
    return out
def trail(cells):
    """trailing zeros and last cell of '1'+cells (Y is preceded by ...001)"""
    s = [1] + [c for c in cells if c != '_']
    z = 0
    while s[-1 - z] == 0: z += 1
    return z, (1 if z == 0 else 0)
def lead0(ss):
    """max number of leading zeros of a continuation (before a 1 or the end)"""
    best = 0; cur = ss; n = 0
    while cur and n < ZMAX + 2:
        cur = pstep(cur, '0'); n += 1
        if cur: best = n
    return best
def can1(ss): return bool(pstep(ss, '1'))
REFN = [0]
def reframe(u, ss):
    """the frame's ss with z,l taken from u; None if the continuation could break the invariant"""
    if any(isinstance(x, Blank) for x in u) or END in ss: return frozenset([END])
    variants = [cells_of(u, 1)] + ([cells_of(u, 0)] if any(isinstance(x, Rep) and x.n.k == 0 for x in u) else [])
    for cs in variants:
        if cs and cs[0] == 1: return None          # Y right after 001 starts with 1: D would read 11
        if not cs and any(pstep(frozenset([q]), '1') for q in ss): return None
    outs = set()
    for cs in variants:
        zn, ln = trail(cs)
        for q in ss:
            if zn + lead0(frozenset([q])) > ZMAX:
                if os.environ.get('REFDBG') and REFN.__setitem__(0, REFN[0] + 1) is None and REFN[0] < 6: print('REF zeros', zn, q, lead0(frozenset([q])), dict((c, sorted(T[q[0]][c])) for c in T[q[0]]), file=sys.stderr)
                return None
            if ln == 1 and can1(frozenset([q])):
                if os.environ.get('REFDBG') and REFN.__setitem__(0, REFN[0] + 1) is None and REFN[0] < 6: print('REF one', q, file=sys.stderr)
                return None
            outs.add((q[0], zn, ln))
    return frozenset(outs)
TOKEN_ENDS = [('tl', 1, 0)] if os.environ.get('CONVNFA') else [('Zend', 1, 0), ('S', 1, 0), ('S', 0, 1)]
def chain_ok(u, ss):
    """PC-end . u . rest must satisfy the invariant for every token-end context"""
    cs = [c for c in cells_of(u, 1) if c != '_']
    for (t, z, l) in TOKEN_ENDS:
        zz, ll = z, l; ok = True
        for c in cs:
            if c == 0:
                zz += 1; ll = 0
                if zz > ZMAX: return False
            else:
                if ll == 1: return False
                zz, ll = 0, 1
        if any(isinstance(x, Blank) for x in u): continue
        for q in ss:
            if q == END: continue
            if zz + lead0(frozenset([q])) > ZMAX: return False
            if ll == 1 and can1(frozenset([q])): return False
    return True
ENDS = collections.Counter()
def normal_end(it, blankleft):
    vs = sorted({v for x in it if isinstance(x, Rep) for v in x.n.c})
    for vals in itertools.product([0, 1, 2], repeat=len(vs)):
        cells = E2.concretize(it, dict(zip(vs, vals)))
        s = ''.join(map(str, cells))
        k = 0
        while s.endswith('01' * (k + 1)): k += 1
        if k == 0: return False
        body = s[:len(s) - 2 * k]
        if blankleft: body = body.lstrip('0')
        if len(body) % 2: body = '0' + body
        g = pg(body) if body else []
        if g is None or any(q < 1 or p < 1 for p, q in g): return False
        if any(p < 2 for p, q in (g[1:] if blankleft else g)): return False
    return True
P11 = (1, 1)
def widen(u, thr=2, words=(P01,)):
    out = list(u); i = 0; res = []
    while i < len(out):
        done = False
        for w in words:
            j = i; n = 0
            while j + 1 < len(out) and not isinstance(out[j], Rep) and not isinstance(out[j+1], Rep) and (out[j], out[j+1]) == w: j += 2; n += 1
            if n >= thr:
                res.append(Rep(w, Lin('w%d' % next(E2.fresh)) + thr)); i = j; done = True; break
        if not done:
            res.append(out[i]); i += 1
    return tuple(res)
def add_chain2(name, u, after):
    """chain for frozen word u from the token ends S, Zend landing in `after`; repeats entered only symbolically"""
    if os.environ.get('LAYER'): after = frozenset(['S_BASE'])   # layer language: a frozen word is followed by a fresh token run
    prev = ['tl'] if os.environ.get('CONVNFA') else (['Zend'] if os.environ.get('CHAINZ') else ['S', 'Zend'])
    items = list(u)
    for i, x in enumerate(items):
        last = i == len(items) - 1
        if isinstance(x, Blank):
            for p in prev: T[p]['_'].add('END')
            return
        if isinstance(x, int):
            nxt = '%s#%d' % (name, i)
            for p in prev: T[p][str(x)].add(nxt)
            prev = [nxt]
        else:
            w = x.word
            nodes = ['%s#%d.%d' % (name, i, t) for t in range(len(w))]
            for p in prev: RUNSTART[w].setdefault(p, set()).add(nodes[1] if len(w) > 1 else nodes[0]) if False else None
            # RUNSTART maps a state to the state after the first letter of w
            RUNSTART.setdefault(w, collections.defaultdict(set))
            for p in prev + [nodes[-1]]: RUNSTART[w][p].add(nodes[0])
            for t in range(len(w) - 1): T[nodes[t]][str(w[t + 1])].add(nodes[t + 1])
            prev = [nodes[-1]]
    # landing: epsilon from the last chain node into `after`
    for p in prev:
        for a in after:
            for ch, tg in list(T[a].items()): T[p][ch] |= tg
            for w in (Z6, P01):
                if a in RUNSTART[w]: RUNSTART[w][p] |= RUNSTART[w][a]
from explore2 import Config, Ctx, S as SYM, m, subst, NeedSplit, TouchContext, Halted
WMAX = 12
def left_items2(kind):
    if kind[0] == 'SW':
        _, st, win, blank = kind
        return ([Blank()] if blank else [Ctx('L'), 1, 1]) + list(win), st
    return E2.left_items(kind)
def strong_ok(items, blank):
    vs = sorted({v for x in items if isinstance(x, Rep) for v in x.n.c})
    for vals in itertools.product([0, 1, 2], repeat=len(vs)):
        cells = E2.concretize(items, dict(zip(vs, vals)))
        st = ''.join(map(str, cells))
        if blank: st = st.lstrip('0')
        if len(st) % 2: st = '0' + st
        if not st: continue
        g = pg(st)
        if g is None or any(q < 1 or p < 1 for p, q in g): return False
        if any(p < 2 for p, q in (g[1:] if blank else g)): return False
    return True
def canon_p(p):
    if p <= 4: return [0, 1] * p
    c = 2 + (p - 2) % 3
    return [0, 1] * c + [Rep(P01x3, Lin('a%d' % next(E2.fresh)) + 1)]
def canon_q(q):
    if q <= 3: return [1, 1] * q
    c = 1 + (q - 1) % 3
    return [1, 1] * c + [Rep(ONES6, Lin('b%d' % next(E2.fresh)) + 1)]
def absc_prefixes(grp):
    """class representatives of the nearest-but-one group: p in {2,3,4,>=5 mod 3}, q in {1,2,3,>=4 mod 3}"""
    vs = sorted({v for x in grp if isinstance(x, Rep) for v in x.n.c})
    if len(vs) > 3: return None
    cls = set()
    for vals in itertools.product(range(7), repeat=len(vs)):
        st = ''.join(map(str, E2.concretize(grp, dict(zip(vs, vals)))))
        if len(st) % 2: st = '0' + st
        g = pg(st) if st else None
        if not g or len(g) != 1: return None
        p, q = g[0]
        if p < 2 or q < 1: return None
        cls.add((min(p, 5 + (p - 5) % 3) if p >= 5 else p, min(q, 4 + (q - 4) % 3) if q >= 4 else q))
    out = []
    if os.environ.get('TOKENS'):
        # counter tokens only (README: digits 2.5 2.1 3.4 4.3, walls 2.3 3.5, W 2.2, left-part and episode groups)
        def cl(p, q): return (min(p, 5 + (p - 5) % 3) if p >= 5 else p, min(q, 4 + (q - 4) % 3) if q >= 4 else q)
        for (p, q) in TOKSET:
            if cl(p, q) in cls: out.append(tuple([0, 1] * p + [1, 1] * q))
        return out
    for p, q in sorted(cls):
        out.append(tuple(canon_p(p) + canon_q(q)))
    return out
TOKSET = [(2, 5), (2, 1), (3, 4), (4, 3), (2, 3), (3, 5), (2, 2), (2, 4), (3, 3), (2, 6), (3, 6), (3, 7), (2, 7),
          (5, 2), (6, 5), (6, 2), (7, 5), (2, 8), (2, 9)]
def try_sw(c):
    l = c.left
    if isinstance(l[0], Blank): blank = True; it = list(l[1:])
    elif len(l) >= 3 and l[1] == 1 and l[2] == 1: blank = False; it = list(l[3:])
    else: return None
    # unroll trailing repeats into explicit cells (keep n-1 copies symbolic) until two group boundaries are explicit
    def lastcells(items, i, k):
        out = []
        j = i - 1
        while j >= 0 and len(out) < k:
            x = items[j]
            out = (list(x.word) if isinstance(x, Rep) else [x]) + out
            j -= 1
        return out[-k:] if len(out) >= k else None
    def firstcell(x):
        return x.word[0] if isinstance(x, Rep) else x
    def bounds_of(items):
        out = []
        for i in range(len(items) - 1, 0, -1):
            if isinstance(items[i], Blank) or firstcell(items[i]) != 0: continue
            lc = lastcells(items, i, 2)
            if lc == [1, 1]: out.append(i)
        return out
    for _ in range(12):
        bs = bounds_of(it)
        if len(bs) >= 2: break
        # unroll the right-most repeat that has at least one guaranteed copy
        j = max([k for k, x in enumerate(it) if isinstance(x, Rep)], default=None)
        if j is None or it[j].n.k < 1: break
        x = it[j]
        it = it[:j] + ([Rep(x.word, x.n - 1)] if (x.n.c or x.n.k > 1) else []) + list(x.word) + it[j + 1:]
    bs = bounds_of(it)
    if os.environ.get('ABS') and len(bs) >= 1 and (len(bs) >= 2 or not blank) and len(it) - bs[0] <= 30 \
            and strong_ok(it[:bs[0]], blank):
        # everything left of the nearest boundary is strong groups behind a '11': keep one abstract strong group
        if os.environ.get('ABSC'):
            pre = absc_prefixes(it[(bs[1] if len(bs) >= 2 else 0):bs[0]])
            if pre is not None: return ('ABSC', c.state, pre, tuple(it[bs[0]:]))
        return ('ABS', c.state, tuple(it[bs[0]:]))
    if os.environ.get('SW1') and len(bs) >= 1 and len(it) - bs[0] <= 40 and strong_ok(it[:bs[0]], blank):
        return (c.state, tuple(it[bs[0]:]), False)
    if len(bs) >= 2:
        i = bs[1]
        if len(it) - i <= 40 and strong_ok(it[:i], blank): return (c.state, tuple(it[i:]), False)
        return None
    if len(it) <= 40: return (c.state, tuple(it), blank)
    return None
SWN = collections.Counter()
def run_move2(kind, u, ss, depth=0):
    left, st = left_items2(kind)
    c = Config(left, st, list(u) + [Ctx('R')] if not (u and isinstance(u[-1], Blank)) else list(u))
    try:
        SYM.run(m, c, stop3, max_moves=20000, rotate=True)
    except NeedSplit as e:
        r = e.args[0]; v = next(iter(r.n.c))
        if kind[0] == 'SW' and not any(isinstance(x, Rep) and v in x.n.c for x in u):
            w = kind[2]   # the variable lives in the window: split the window into two new SW frames
            return [(kind, u, ss, ('sw', kind[1], subst(w, v, Lin(0)), kind[3])),
                    (kind, u, ss, ('sw', kind[1], subst(w, v, Lin('s%d' % next(E2.fresh)) + 1), kind[3]))]
        return run_move2(kind, subst(u, v, Lin(0)), ss, depth + 1) + \
               run_move2(kind, subst(u, v, Lin('s%d' % next(E2.fresh)) + 1), ss, depth + 1)
    except TouchContext as e:
        if str(e) == 'R':
            if u and not isinstance(u[-1], Blank):
                sw = try_sw(c)
                if sw is not None and sw[0] == 'ABSC':
                    return [(kind, u, ss, ('sw', sw[1], tuple(pre) + sw[3], False)) for pre in sw[2]]
                if sw is not None and sw[0] == 'ABS':
                    _, st0, right = sw
                    out = []
                    for pp in ([0, 1, 0, 1], [0, 1, 0, 1, Rep(P01, Lin('a%d' % next(E2.fresh)) + 1)]):
                        for qq in ([1, 1], [1, 1, Rep((1, 1), Lin('b%d' % next(E2.fresh)) + 1)]):
                            out.append((kind, u, ss, ('sw', st0, tuple(pp + qq) + right, False)))
                    return out
                if sw is not None:
                    SWN[sw[0]] += 1
                    return [(kind, u, ss, ('sw',) + sw)]
            if depth < 30:
                out = []
                for ch in '01':
                    ss2 = pstep(ss, ch)
                    if ss2: out += run_move2(kind, u + (int(ch),), ss2, depth + 1)
                if pstep(ss, '_'): out += run_move2(kind, u + (Blank(),), frozenset([END]), depth + 1)
                lastw = u[-1].word if u and isinstance(u[-1], Rep) else None
                for w in ((Z6, P01, W8) if os.environ.get('CONVNFA') else (Z6, P01)):
                    if w != lastw:
                        ss2 = prep(ss, w)
                        if ss2: out += run_move2(kind, u + (Rep(w, Lin('r%d' % next(E2.fresh)) + 1),), ss2, depth + 1)
                return out
        return [(kind, u, ss, ('err', 'touch %s' % e))]
    except Halted:
        return [(kind, u, ss, ('halt',))]
    except TimeoutError:
        raise
    except Exception as e:
        return [(kind, u, ss, ('err', '%s %s' % (type(e).__name__, e)))]
    it, blankleft = left_ok(c.left)
    r = c.right[3:]
    if r and isinstance(r[-1], Ctx): r = r[:-1]
    return [(kind, u, ss, ('ok', it, blankleft, tuple(r)))]
ONES6 = (1,) * 6; P01x3 = (0, 1) * 3
def residues(L, m):
    """possible values of the Lin L mod m (variables >= 0)"""
    out = {L.k % m}
    for v, a in L.c.items():
        out = {(r + a * x) % m for r in out for x in range(m)}
    return out
def merge_reps(items):
    out = []
    for x in items:
        if out and isinstance(x, Rep) and isinstance(out[-1], Rep) and out[-1].word == x.word and len(x.word) > 2:
            out[-1] = Rep(x.word, Lin('m%d' % next(E2.fresh)) + min(2, out[-1].n.k + x.n.k))
        else: out.append(x)
    return out
def rotate_reps(items):
    items = list(items); changed = True
    while changed:
        changed = False
        for i in range(len(items) - 1):
            x, y = items[i], items[i + 1]
            if isinstance(x, Rep) and x.word[0] == 1 and len(set(x.word)) > 1 and isinstance(y, int) and y == x.word[0]:
                items[i:i + 2] = [y, Rep(x.word[1:] + x.word[:1], x.n)]; changed = True; break
    return items
ONEX = int(os.environ.get('ONEX', '12')); ONEMIN = int(os.environ.get('ONEMIN', '6')); PAIRX = int(os.environ.get('PAIRX', '6'))
def norm_window(win):
    """merge runs of 1s and of 01-pairs into (explicit prefix + one symbolic block), splitting by residue
    (ones mod 6, 01-pairs mod 3); returns a list of windows covering the original"""
    items = merge_reps(rotate_reps(list(win))); outs = [[]]
    i = 0
    while i < len(items):
        x = items[i]
        is1 = lambda y: (isinstance(y, int) and y == 1) or (isinstance(y, Rep) and set(y.word) == {1})
        isP = lambda y: isinstance(y, Rep) and y.word in (P01, P01x3)
        if is1(x):
            j = i; L = Lin(0)
            while j < len(items) and is1(items[j]):
                y = items[j]; L = L + (Lin(1) if isinstance(y, int) else len(y.word) * y.n); j += 1
            if not L.c and L.k > ONEX:
                c0 = L.k % 6
                while c0 < ONEX - 6: c0 += 6
                blocks = [[1] * c0 + [Rep(ONES6, Lin('q%d' % next(E2.fresh)) + 1)]]
            elif not L.c:
                blocks = [[1] * L.k]
            else:
                blocks = []
                for r in sorted(residues(L, 6)):
                    c0 = r
                    if L.k > 500: raise ValueError('huge ones run')
                    while c0 < min(L.k, ONEMIN): c0 += 6
                    if c0 >= L.k: blocks.append([1] * c0)   # exact value only if reachable (sound cover)
                    blocks.append([1] * c0 + [Rep(ONES6, Lin('q%d' % next(E2.fresh)) + 1)])
            outs = [o + b for o in outs for b in blocks]; i = j; continue
        if isP(x) or (isinstance(x, int) and x == 0 and i + 1 < len(items) and items[i+1] == 1):
            j = i; N = Lin(0); seenrep = False
            while j < len(items):
                y = items[j]
                if isP(y): N = N + (len(y.word) // 2) * y.n; j += 1; seenrep = True; continue
                if isinstance(y, int) and y == 0 and j + 1 < len(items) and items[j+1] == 1 and not is1(items[j+2]) if j + 2 < len(items) else (isinstance(y, int) and y == 0 and j + 1 < len(items) and items[j+1] == 1):
                    N = N + 1; j += 2; continue
                break
            if j == i:
                outs = [o + [x] for o in outs]; i += 1; continue
            if not seenrep and N.k > PAIRX:
                c0 = N.k % 3
                while c0 < PAIRX - 3: c0 += 3
                outs = [o + [0, 1] * c0 + [Rep(P01x3, Lin('p%d' % next(E2.fresh)) + 1)] for o in outs]; i = j; continue
            if not seenrep or not N.c:
                outs = [o + items[i:j] for o in outs]; i = j; continue
            blocks = []
            for r in sorted(residues(N, 3)):
                c0 = r
                if N.k > 500: raise ValueError('huge 01 run')
                while c0 < min(N.k, 3): c0 += 3
                if c0 >= N.k: blocks.append([0, 1] * c0)
                blocks.append([0, 1] * c0 + [Rep(P01x3, Lin('p%d' % next(E2.fresh)) + 1)])
            outs = [o + b for o in outs for b in blocks]; i = j; continue
        outs = [o + [x] for o in outs]; i += 1
    return [tuple(w) for o in outs for w in split0(tuple(o))]   # no zero-minimum repeats in windows (they hung symtm)
def split0(u):
    outs = [()]
    for x in u:
        if isinstance(x, Rep) and x.n.k == 0 and x.n.c:
            outs = [o + (Rep(x.word, x.n + 1),) for o in outs] + [o for o in outs]
        else:
            outs = [o + (x,) for o in outs]
    return outs
def isPass(g): p, q = g; return p >= 1 and q >= 2 and q % 3 != 1
def next_kinds2(it, blankleft, kind):
    vs = sorted({v for x in it if isinstance(x, Rep) for v in x.n.c})
    ks = set()
    for vals in itertools.product([0, 1, 2], repeat=len(vs)):
        cells = E2.concretize(it, dict(zip(vs, vals)))
        st = ''.join(map(str, cells))
        if blankleft: st = st.lstrip('0')
        if len(st) % 2: st = '0' + st
        g = pg(st) if st else []
        if g is None: return None
        if any(q < 1 or p < 1 for p, q in g): return None
        if any(p < 2 for p, q in (g[1:] if blankleft else g)): return None
        ctx = not blankleft
        j = len(g) - 1
        while j >= 0 and isPass(g[j]): j -= 1
        if j < 0:
            if g:
                ks.add(('RA',))
                if ctx: ks.add(('OVF',))
            else:
                if ctx: ks.add(('RA',)); ks.add(('OVF',)); ks.add(('EE', 3, 'ctx'))
                else: return None
            continue
        p, q = g[j]
        if j == len(g) - 1:
            if q == 1 and p >= 2: ks.add(('EE', p + 1, 'ctx' if (len(g) > 1 or ctx) else 'blank'))
            elif p >= 2 and q >= 4 and q % 3 == 1: ks.add(('RA',))
            elif p == 1 and q % 3 == 1 and j == 0 and not ctx: ks.add(('OVF',))
            else: return None
        else:
            if p >= 2 and q % 3 == 1: ks.add(('RA',))
            elif p == 1 and q % 3 == 1 and j == 0 and not ctx: ks.add(('OVF',))
            else: return None
    return ks
SWSS = {}
PARENT = {}
def explore(starts, maxstates):
    SWSS.clear()
    seen = {}; bad = []; viol = []
    todo = list(starts)
    while todo and len(seen) < maxstates:
        kind, u, ss = todo.pop()
        kk = (kind[0], kind[1], key(kind[2]), kind[3]) if kind[0] == 'SW' else kind
        if len(seen) % int(os.environ.get("PEVERY", "20000")) == 0: print('   frames', len(seen), collections.Counter(k[0][0] for k in seen).most_common(4), file=sys.stderr, flush=True)
        if kind[0] == 'SW' and os.environ.get('SWMERGE'):
            old = SWSS.get(kk, frozenset())
            if ss <= old: continue
            ss = old | ss; SWSS[kk] = ss
        k0 = (kk, key(u), ss)
        if k0 in seen: continue
        if kind == ('OVF',):
            seen[k0] = 'ovf'
            if not chain_ok(u, ss): viol.append(('chain', key(u), sorted(ss)))
            u = widen(u); ku = key(u); old = NEST.get(ku, (u, frozenset()))[1]
            _base = frozenset(q[0] for q in ss if not (os.environ.get("BASEONLY") and str(q[0]).startswith("N")))
            NEST[ku] = (u, old | (_base or frozenset(q[0] for q in ss)))
            continue
        import time, signal
        def _h(*a): raise TimeoutError()
        signal.signal(signal.SIGALRM, _h); signal.alarm(20)
        t0 = time.time(); os.environ.get("VERBOSE") and print("  start", kind, key(u)[:12], file=sys.stderr, flush=True)
        try: res = run_move2(kind, u, ss)
        except TimeoutError:
            res = []; bad.append((kind, key(u), ('timeout',))); print('TIMEOUT', kind, key(u), sorted(ss)[:3], file=sys.stderr, flush=True)
        signal.alarm(0)
        os.environ.get("VERBOSE") and print("  move", kind, key(u)[:10], len(ss), "->", len(res), round(time.time()-t0, 1), file=sys.stderr, flush=True)
        seen[k0] = len(res)
        for kd, uu, ss2, r in res:
            if r[0] == 'sw':
                for wn in norm_window(r[2]):
                    todo.append((('SW', r[1], wn, r[3]), (), ss2)); PARENT.setdefault((('SW', r[1], key(wn), r[3]), key(()), ss2), (k0, key(uu)))
                continue
            if r[0] != 'ok': bad.append((kd, key(uu), r)); continue
            _, it, blankleft, uo = r
            ks = next_kinds2(it, blankleft, kd)
            if ks is None:
                if (uo and isinstance(uo[-1], Blank)) and normal_end(it, blankleft):
                    ENDS[(kd, key(uu))] += 1
                    continue   # normal end: back to an ordinary frame (checked: pushed groups strong)
                bad.append((kd, key(uu), ('bad-groups', [str(x) for x in it], key(uo)))); continue
            uo, tail = split_tail(uo) if os.environ.get('ETAIL') else (uo, False)
            for uo1 in split0(uo):
                ssn = reframe(uo1, frozenset([('ET', 0, 1)])) if tail else reframe(uo1, ss2)
                if ssn is None: viol.append(('reframe', kd, key(uu), key(uo1), sorted(ss2))); continue
                uo1 = widen(uo1, 3)
                for k in ks:
                    todo.append((k, uo1, ssn)); PARENT.setdefault((k, key(uo1), ssn), (k0, key(uu)))
    return seen, bad, viol
STARTS = [(('EE', 1, 'blank'), (0, 0, 1, 0, 1, Rep(Z6, Lin('n') + 1)), frozenset([('Zend', 1, 0)])),
          (('EE', 1, 'blank'), (0, 0, 1, 0, 1), frozenset([('ST', 0, 1)]))]
if os.environ.get('NOST'): STARTS = STARTS[:1]
if os.environ.get('CONVNFA'): STARTS = [(('EE', 1, 'blank'), (0, 0, 1, 0, 1), frozenset([('S', 0, 1)]))]   # real Y after a double overflow starts 00101 Z6 (macro runs)
if __name__ == '__main__':
    maxst = int(sys.argv[1]); rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    for rd in range(1, rounds + 1):
        if rd > 1 and os.environ.get("ONE"): break
        nn = {k: v[1] for k, v in NEST.items()}
        for _ in range(2):
            for k, (u, after) in NEST.items(): add_chain2('N%d' % abs(hash(k)), u, after)
        seen, bad, viol = explore(STARTS, maxst)
        print('round', rd, 'frames', len(seen), 'nested', len(NEST), 'bad', len(bad), 'viol', len(viol), flush=True)
        if {k: v[1] for k, v in NEST.items()} == nn: break
    for b in collections.Counter(str(b)[:200] for b in bad).most_common(12): print('BAD', b)
    for v in collections.Counter(str(v)[:200] for v in viol).most_common(12): print('VIOL', v)
    for k, (u, a) in NEST.items(): print('NEST', k, sorted(a))
    print('kinds', collections.Counter(k[0] for k in seen)); print('normal ends', sum(ENDS.values()))
