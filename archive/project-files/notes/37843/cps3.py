"""n-gram closed-set search for the relaxed system of 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---.

Relaxed system: at any round start whose tape begins  m | ...  the first run may be removed (the budget runs out
early).  Every tape of the real run is a tape of the relaxed system, so if no reachable relaxed tape halts, the
machine does not halt.

Tokens: '^' left end; 'T' = (| 1)^k then the blank end, k >= 0; '|' separator 00110; ints 1..K runs (01)^n;
'E'/'O' runs longer than K (by parity); 'w<cells>' cursor words; ('G', tail) a gap: any word of units (x |), x >= 2,
whose last NG-1 tokens (or the tokens before it) are `tail`.  A window is a tuple starting with '^' and ending
with 'T' or open (then it continues with any tokens allowed by the n-gram set N).
"""
import sys, os, itertools, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
from tok import PEng, Need
from scan import segs

K = int(os.environ.get('K', 4))
NG = int(os.environ.get('NG', 4))
MR = int(os.environ.get('MR', 6))    # tokens kept after the moving cursor's word
CL = int(os.environ.get('CL', 4))    # tokens kept near any word before compressing units into a gap
MAXW = 60
TK = (0, 1, 2, 3, 4)               # tail lengths tried for T (3 and 4 must agree)
SENT = 701                          # sentinel run lengths for gaps: SENT + 2*i (odd)


def isrun(t): return type(t) is int or t in ('E', 'O')
def isword(t): return type(t) is str and t.startswith('w')
def isgap(t): return type(t) is tuple
def par(t): return t % 2 if type(t) is int else (1 if t == 'O' else 0)
def ab(v): return v if v <= K else ('O' if v % 2 else 'E')
def bigunit(t): return t in ('E', 'O') or (type(t) is int and t >= 2)


def norm2(toks):
    out = []
    for x in toks:
        if type(x) is list:
            if x[0] == 0: continue
            if out and type(out[-1]) is list: out[-1] = [out[-1][0] + x[0]]
            else: out.append([x[0]])
        elif x == 1 and out and out[-1] == 0:
            out.pop()
            if out and type(out[-1]) is list: out[-1] = [out[-1][0] + 1]
            else: out.append([1])
        else:
            out.append(x)
    return out


def realize(win, setting, k):
    """Concrete tok list of a window (without '^'); gaps -> sentinel unit, T -> k units (| 1) + end."""
    out = []; j = 0; g = 0; whole = False
    for t in win[1:]:
        if t == '|': out += [0, [1], 1, 0]
        elif isword(t): out += [int(c) for c in t[1:]]
        elif type(t) is int: out.append([t])
        elif t in ('E', 'O'): out.append([setting[j]]); j += 1
        elif isgap(t): out += [[SENT + 2 * g], 0, [1], 1, 0]; g += 1
        elif t == 'T':
            for _ in range(k): out += [0, [1], 1, 0, [1]]
            whole = True
        else: raise ValueError(t)
    out = norm2(out)
    if whole:
        while out and out[-1] == 0: out.pop()
    return out, whole


def rnd(toks, whole):
    e = PEng(); e.whole = whole
    for x in reversed(toks):
        e.R.append([x[0]] if type(x) is list else x)
    try:
        ok = e.run_event()
    except Need:
        return 'need'
    if not ok: return 'halt'
    new = [([x[0]] if type(x) is list else x) for x in reversed(e.R)]
    return segs(norm2(new))


def tok_of(g):
    out = []
    for x in g:
        if type(x) is int: out.append(x)
        elif x == '|': out.append('|')
        else: out.append('w' + x.strip('"'))
    return out


class Odd(Exception):
    pass


def combine(ga, gb, gaps, whole):
    """Abstract result from two settings; sentinels -> gaps; trailing (| 1)* -> T."""
    a = tok_of(ga); b = tok_of(gb)
    if len(a) != len(b): raise Odd(('shape', ga, gb))
    out = []
    for x, y in zip(a, b):
        if type(x) is int:
            if type(y) is not int: raise Odd(('kind', ga, gb))
            if SENT <= x < SENT + 2 * len(gaps) and x == y and (x - SENT) % 2 == 0:
                out.append(gaps[(x - SENT) // 2]); continue
            if x == y: out.append(ab(x))
            elif x % 2 == y % 2 and x > K and y > K: out.append(ab(x))
            else: raise Odd(('run', x, y, ga, gb))
        else:
            if x != y: raise Odd(('tok', ga, gb))
            out.append(x)
    if sum(1 for t in out if isgap(t)) != len(gaps): raise Odd(('gap lost', ga))
    # each gap must be preceded by '|' and followed by '|'
    for i, t in enumerate(out):
        if isgap(t):
            if i + 1 >= len(out) or out[i + 1] != '|' or i == 0 or out[i - 1] not in ('|',) and not isgap(out[i - 1]):
                raise Odd(('gap context', out))
    # gaps: out has gap token followed by '|' (the sentinel unit is "run |"): drop that '|'
    o2 = []; i = 0
    while i < len(out):
        if isgap(out[i]): o2.append(out[i]); i += 2
        else: o2.append(out[i]); i += 1
    if whole:
        while len(o2) >= 2 and o2[-1] == 1 and o2[-2] == '|': o2 = o2[:-2]
        o2.append('T')
    return tuple(o2)


def base(p):
    v = K + 1
    return v if v % 2 == p else v + 1


ACACHE = {}


def absround(win):
    if win not in ACACHE:
        try:
            ACACHE[win] = absround_(win)
        except Odd as e:
            ACACHE[win] = e
    r = ACACHE[win]
    if isinstance(r, Odd): raise r
    return r


def absround_(win):
    """Successor windows of one round (each starting with '^'), or 'need'."""
    bigs = [i for i, t in enumerate(win) if t in ('E', 'O')]
    words = [i for i, t in enumerate(win) if isword(t)]
    gaps = [t for t in win if isgap(t)]
    hasT = win[-1] == 'T'
    def run(fixed):
        res = set()
        ks = TK if hasT else (None,)
        per_k = {}
        for k in ks:
            sa = []; sb = []
            for j, i in enumerate(bigs):
                p = par(win[i])
                sa.append(fixed.get(i, 1000 + 40 * j + p)); sb.append(fixed.get(i, 3000 + 80 * j + p))
            ta, whole = realize(win, sa, k or 0); tb, _ = realize(win, sb, k or 0)
            ra = rnd(ta, whole); rb = rnd(tb, whole)
            if ra == 'need' or rb == 'need':
                assert ra == rb == 'need' and not whole
                return 'need'
            if ra == 'halt' or rb == 'halt':
                if ra != rb: raise Odd('halt mismatch')
                res.add('HALT'); per_k[k] = 'HALT'; continue
            r = ('^',) + combine(ra, rb, gaps, whole)
            res.add(r); per_k[k] = r
        if hasT and per_k[3] != per_k[4]: raise Odd(('tail not uniform', win, per_k[3], per_k[4]))
        return res
    g = run({})
    if g == 'need': return 'need'
    res = set(g)
    cand = []
    for i in bigs:
        if i == 1 or any(abs(i - w) <= 3 for w in words):
            for v in (base(par(win[i])), base(par(win[i])) + 2):
                r = run({i: v})
                if r == 'need': return 'need'
                if r != g: cand.append(i); break
    for k in range(1, len(cand) + 1):
        for S in itertools.combinations(cand, k):
            for vs in itertools.product(*[(base(par(win[i])), base(par(win[i])) + 2) for i in S]):
                r = run(dict(zip(S, vs)))
                if r == 'need': return 'need'
                res |= r
    return res


def active(win):
    """Indices of cursor words that can stop the head (not the passable 1 "1" between separators)."""
    out = []
    for i, t in enumerate(win):
        if not isword(t): continue
        if t == 'w1' and i >= 2 and win[i - 1] == 1 and (win[i - 2] == '|' or isgap(win[i - 2])) \
                and i + 1 < len(win) and win[i + 1] == '|':
            continue
        out.append(i)
    return out


def segments(win):
    """The window cut at its gaps; each later segment starts with the gap's tail."""
    segs_ = [[]]
    for t in win:
        if isgap(t): segs_.append(list(t[1]))
        else: segs_[-1].append(t)
    return segs_


def virt(win):
    return segments(win)[-1]


class CPS:
    def __init__(s):
        s.N = set(); s.ver = 0; s.seen = {}; s.work = collections.deque(); s.halts = []; s.parent = {}
        s.nexts_cache = {}

    def rec(s, win):
        for v in segments(win):
            for i in range(len(v) - NG + 1):
                g = tuple(v[i:i + NG])
                if g not in s.N:
                    s.N.add(g); s.ver += 1; s.nexts_cache.clear()

    def nexts(s, win):
        v = virt(win)
        ctx = tuple(v[-(NG - 1):])
        if ctx not in s.nexts_cache:
            s.nexts_cache[ctx] = sorted({g[-1] for g in s.N if g[:-1] == ctx}, key=str)
        return s.nexts_cache[ctx]

    def compress(s, win):
        """Inert units after a '|' or a gap, far from active words and from an open end, go into gaps:
        (x |) with x >= 2, and (1 "1" |) which the head passes."""
        win = list(win)
        changed = True
        while changed:
            changed = False
            words = active(win)
            open_end = win[-1] != 'T'
            for i in range(3, len(win) - 1):
                if not (win[i - 1] == '|' or isgap(win[i - 1])): continue
                if bigunit(win[i]) and win[i + 1] == '|': L = 2
                elif win[i] == 1 and i + 2 < len(win) and win[i + 1] == 'w1' and win[i + 2] == '|': L = 3
                else: continue
                if any(i - CL < w < i + L + CL for w in words): continue
                if open_end and len(win) - (i + L) < NG - 1: continue
                if not words and win[-1] == 'T' and len(win) - (i + L) < CL: continue
                unit = win[i:i + L]
                if isgap(win[i - 1]):
                    tail = tuple((list(win[i - 1][1]) + unit)[-(NG - 1):])
                    win[i - 1:i + L] = [('G', tail)]
                else:
                    before = virt(win[:i])
                    if len(before) + L < NG - 1: continue
                    tail = tuple((before + unit)[-(NG - 1):])
                    win[i:i + L] = [('G', tail)]
                changed = True
                break
        # merge adjacent gaps
        out = []
        for t in win:
            if isgap(t) and out and isgap(out[-1]): out[-1] = t
            else: out.append(t)
        return tuple(out)

    def normalize(s, win):
        s.rec(win)
        win = s.compress(win)
        words = active(win)
        if words:
            fw = words[0]
            # a gap shortly after the moving cursor: forget from the gap on
            for i in range(fw + 1, min(len(win), fw + 1 + MR)):
                if isgap(win[i]): win = win[:i]; break
            if len(win) > fw + 1 + MR:
                win = win[:fw + 1 + MR]
        return tuple(win)

    def expand(s, win, out, vis):
        if win in vis: return
        vis.add(win)
        if len(vis) > 300000: raise AssertionError(('expansion too big', win))
        try:
            r = absround(win)
        except Odd as e:
            print('ODD', e, 'in', win, flush=True); s.halts.append(('odd', win)); return
        if r != 'need':
            open_end = win[-1] != 'T'
            good = True
            for x in r:
                if x == 'HALT': continue
                if open_end and tuple(virt(x)[-(NG - 1):]) != tuple(virt(win)[-(NG - 1):]):
                    good = False; break
            if good:
                out.extend(r); return
        if win[-1] == 'T': raise AssertionError(('need with T', win))
        if len(win) > MAXW: raise AssertionError(('window too long', win))
        for t in s.nexts(win):
            s.expand(s.compress(win + (t,)), out, vis)

    def births(s, win):
        rest = win[3:]
        if rest and not isgap(rest[0]):
            return [('^', '|') + rest]
        return s.left_units(rest)

    def left_units(s, rest):
        """The tape  ^ | (hidden units) rest  with its first one or two units written out, from the n-grams."""
        out = []
        def units_after(seq):
            if len(seq) >= NG - 1:
                ctx = tuple(seq[-(NG - 1):])
                for g in s.N:
                    if g[:-1] == ctx: yield g[-1]
            else:
                k = len(seq)
                for g in s.N:
                    if list(g[:k]) == list(seq): yield g[k]
        def dfs(seq, k):
            if k > 0:
                out.append(('^', '|') + tuple(seq[3:]) + tuple(rest))
            if k == 2: return
            for x in sorted(set(units_after(seq)), key=str):
                if bigunit(x):
                    seq2 = seq + [x]
                    if '|' in set(units_after(seq2)): dfs(seq2 + ['|'], k + 1)
                elif x == 1:
                    seq2 = seq + [1]
                    if 'w1' in set(units_after(seq2)) and '|' in set(units_after(seq2 + ['w1'])):
                        dfs(seq2 + ['w1', '|'], k + 1)
        for g in {g[:3] for g in s.N if g[0] == '^' and isrun(g[1]) and g[2] == '|'}:
            dfs(list(g), 0)
        return out

    def regen(s):
        """Every start  ^ | ...  of a tape whose first run has run out, from the n-grams."""
        out = []
        L = 6
        def dfs(seq):
            if len(seq) - 3 >= L or seq[-1] == 'T':
                out.append(('^', '|') + tuple(seq[3:])); return
            ctx = tuple(seq[-(NG - 1):])
            for t in sorted({g[-1] for g in s.N if g[:-1] == ctx}, key=str):
                dfs(seq + [t])
        for g in [g for g in s.N if g[0] == '^' and isrun(g[1]) and g[2] == '|']:
            dfs(list(g))
        return out

    def step(s, cfg):
        out = []
        vis = set()
        try:
            s.expand(cfg, out, vis)
        except AssertionError as e:
            print('BIG', show(cfg), '::', show(e.args[0][1]) if type(e.args[0]) is tuple else e, flush=True)
            s.halts.append(('big', cfg)); return
        succ = []
        for x in out:
            if x == 'HALT':
                s.halts.append(('halt', cfg)); print('HALT from', cfg, flush=True); continue
            succ.append(x)
        if len(cfg) > 2 and isrun(cfg[1]) and cfg[2] == '|':
            succ += s.births(cfg)
        for w in succ:
            if len(w) > 2 and w[1] == '|' and isgap(w[2]):
                s.rec(w)
                for w2 in s.left_units(w[2:]): s.add(s.normalize(w2), cfg)
                continue
            s.add(s.normalize(w), cfg)

    def add(s, cfg, par_):
        if cfg not in s.seen:
            s.seen[cfg] = -1; s.work.append(cfg); s.parent[cfg] = par_

    def run(s, init, maxcfg=3000000, maxhalts=5):
        s.add(s.normalize(tuple(init)), None)
        it = 0
        while True:
            while s.work:
                cfg = s.work.popleft()
                s.seen[cfg] = s.ver
                s.step(cfg)
                it += 1
                if it % 2000 == 0:
                    print(f'{it} steps, {len(s.seen)} configs, {len(s.N)} n-grams, {len(s.halts)} halts', flush=True)
                if len(s.seen) > maxcfg or len(s.halts) >= maxhalts: return False
            stale = [c for c, v in s.seen.items() if v != s.ver]
            print(f'pass done: {len(s.seen)} configs, {len(s.N)} n-grams, {len(stale)} stale', flush=True)
            if not stale: break
            for c in stale:
                s.seen[c] = -1; s.work.append(c)
        print(f'closed: {len(s.seen)} configs, {len(s.N)} n-grams, {len(s.halts)} halts')
        return not s.halts

    def trace(s, cfg):
        out = []
        while cfg is not None:
            out.append(cfg); cfg = s.parent.get(cfg)
        return out[::-1]


def init_from_real(rounds):
    from tok import Sim
    sim = Sim(); sim.run(max_rounds=rounds)
    t = ['^'] + [ab(x) if type(x) is int else x for x in tok_of(segs(sim.toks))]
    while len(t) >= 3 and t[-1] == 1 and t[-2] == '|': t = t[:-2]
    return t + ['T']


def show(w):
    return ' '.join('G' if isgap(t) else str(t) for t in w)


if __name__ == '__main__':
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    init = init_from_real(R)
    print('init', show(init))
    c = CPS(); ok = c.run(init)
    for kind, h in c.halts[:3]:
        print('---', kind)
        for w in c.trace(h)[-12:]: print('  ', show(w))
