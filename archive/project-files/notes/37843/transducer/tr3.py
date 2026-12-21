"""A round of the relaxed run of 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA--- as a left-to-right transducer on tokens,
and a closure of n-gram languages under it.

Tokens: maximal runs (01)^n (1..K exact, 'E'/'O' longer by parity) and the cell words between them ('w' + cells,
always 1^a 0^b); '^', '$' the tape ends.  This split is canonical, so a change in one place leaves the rest alone.

The head's right pass reads separators 00110 and runs (the greedy parser H) until a cursor cell.  It then changes a
segment: from the latest run/'0' boundary with two separators before the cursor (or from the end of the previous
segment, or from '^').  Either the head turns back (the round ends), or it leaves the segment to the right in state
A at a run's end and goes on: then the segment's change is found with a stand-in turn after it, and the head reads on.
"""
import sys, os, collections, itertools, time
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
from tok import PEng, Need

N = int(os.environ.get('NG', 6))
K = int(os.environ.get('K', 4))
MAXW = int(os.environ.get('MAXW', 40))
MARGIN = int(os.environ.get('MARGIN', 1))

class Long(Exception): pass
class CEng(PEng):
    def step(s):
        s.nc = getattr(s, 'nc', 0) + 1
        if s.nc > 50000: raise Long()
        PEng.step(s)

def isrun(t): return type(t) is int or t in ('E', 'O')
def isword(t): return type(t) is str and t[0] == 'w'
def par(t): return t % 2 if type(t) is int else (1 if t == 'O' else 0)
def ab(v): return v if v <= K else ('O' if v % 2 else 'E')

def norm(items):
    out = []
    for x in items:
        if type(x) is list:
            if x[0] == 0: continue
            if out and type(out[-1]) is list: out[-1] = [out[-1][0] + x[0]]
            else: out.append([x[0]])
        elif x == 1 and out and out[-1] == 0:
            out.pop()
            if out and type(out[-1]) is list: out[-1] = [out[-1][0] + 1]
            else: out.append([1])
        else: out.append(x)
    return out

def toks_of(items):
    out = []; buf = ''
    for x in items:
        if type(x) is list:
            if buf: out.append('w' + buf); buf = ''
            out.append(x[0])
        else: buf += str(x)
    if buf: out.append('w' + buf)
    return out

def conc(toks, setting):
    out = []; j = 0
    for t in toks:
        if isword(t): out += [int(c) for c in t[1:]]
        elif type(t) is int: out.append([t])
        else: out.append([setting[j]]); j += 1
    return norm(out)

def rnd(items, whole):
    e = CEng(); e.whole = whole
    for x in reversed(items): e.R.append([x[0]] if type(x) is list else x)
    try: ok = e.run_event()
    except Need: return ('need', e.st)
    except Long: raise AssertionError(('nonreturning', items[:30]))
    if not ok: return ('halt',)
    new = norm([([x[0]] if type(x) is list else x) for x in reversed(e.R)])
    if whole:
        while new and new[-1] == 0: new.pop()
    return ('ok', toks_of(new))

def combine(a, b):
    if len(a) != len(b): raise AssertionError(('shape', a, b))
    out = []
    for x, y in zip(a, b):
        if type(x) is int:
            if type(y) is not int: raise AssertionError(('kind', a, b))
            if x == y or (x % 2 == y % 2 and x > K and y > K): out.append(ab(x))
            else: raise AssertionError(('val', a, b))
        else:
            if x != y: raise AssertionError(('word', a, b))
            out.append(x)
    return tuple(out)

def base(p):
    v = K + 1
    return v if v % 2 == p else v + 1

def absround(toks, whole):
    """'need', 'needA' (the head reads past the end in state A), or a set of results ('HALT' or token tuples)."""
    bigs = [i for i, t in enumerate(toks) if t in ('E', 'O')]
    def run(fixed):
        sa = []; sb = []
        for j, i in enumerate(bigs):
            p = par(toks[i])
            sa.append(fixed.get(i, 1000 + 40 * j + p)); sb.append(fixed.get(i, 3000 + 80 * j + p))
        ra = rnd(conc(toks, sa), whole); rb = rnd(conc(toks, sb), whole)
        if ra[0] == 'need' or rb[0] == 'need':
            return 'needA' if all(x[0] != 'need' or x[1] == 'A' for x in (ra, rb)) else 'need'
        if ra[0] == 'halt' or rb[0] == 'halt':
            if ra[0] != rb[0]: raise AssertionError('halt mismatch')
            return 'HALT'
        return combine(ra[1], rb[1])
    g = run({})
    if g in ('need', 'needA'): return g
    res = {g}; cand = []
    vals = lambda i: [base(par(toks[i])) + d for d in (0, 2, 4)]
    for i in bigs:
        for v in vals(i):
            r = run({i: v})
            if r in ('need', 'needA'): return 'need'
            if r != g: cand.append(i); break
    for k in range(1, len(cand) + 1):
        for S in itertools.combinations(cand, k):
            for vs in itertools.product(*[vals(i) for i in S]):
                r = run(dict(zip(S, vs)))
                if r in ('need', 'needA'): return 'need'
                res.add(r)
    return res

SEPI = (0, 'r1', 1, 0)
def h_items(t):
    if isword(t): return [int(c) for c in t[1:]]
    return ['r1' if t == 1 else 'R']

def h_scan(toks):
    """H over toks from a run boundary: (separators, index of the token holding the first cursor cell or None)."""
    b = []; src = []; seps = 0
    for i, t in enumerate(toks):
        if t == '$':
            if b: return seps, src[0]
            return seps, i
        it = h_items(t); b += it; src += [i] * len(it)
        while b:
            if b[0] in ('r1', 'R'): b.pop(0); src.pop(0); continue
            if tuple(b[:4]) == SEPI: del b[:4]; del src[:4]; seps += 1; continue
            if len(b) < 4 and tuple(b) == SEPI[:len(b)]: break
            return seps, src[0]
    return seps, None

def h_sepruns(toks):
    """Indices of the runs that are the middle of a separator, as H reads toks from a run boundary."""
    b = []; src = []; out = set()
    for i, t in enumerate(toks):
        if t == '$': break
        it = h_items(t); b += it; src += [i] * len(it)
        while b:
            if b[0] in ('r1', 'R'): b.pop(0); src.pop(0); continue
            if tuple(b[:4]) == SEPI: out.add(src[1]); del b[:4]; del src[:4]; continue
            if len(b) < 4 and tuple(b) == SEPI[:len(b)]: break
            return out
    return out

def dec(b):
    if b == 'E': return ['O']
    if b == 'O': return [K, 'E'] if K % 2 == 0 else ['E']
    return [b - 1] if b > 1 else []

ST = ['w0', 1, 'w10', 2, 'w1', 4]; STR = ['w0', 1, 'w10', 4, 'w0', 4]
BADW = {'w1100', 'w11100'}

class Lang:
    def __init__(s):
        s.G = set(); s.idx = collections.defaultdict(set); s.new = 0; s.par = {}; s.bad = []
    def key(s, seq): return tuple(seq[-(N - 1):]) if len(seq) >= N - 1 else tuple(seq)
    def addg(s, g, why):
        if g in s.G: return
        s.G.add(g); s.new += 1; s.par[g] = why
        for i in range(len(g) - 2):
            if g[i] in BADW and g[i + 1] == 1 and isword(g[i + 2]) and g[i + 2].startswith('w10'): s.bad.append(g); break
        if g[0] == '^':
            for k in range(1, len(g)): s.idx[g[:k]].add(g[k])
        if len(g) == N: s.idx[g[:-1]].add(g[-1])
    def rec(s, seq, why):
        seq = tuple(seq)
        if len(seq) >= N:
            for i in range(len(seq) - N + 1): s.addg(seq[i:i + N], why)
        else:
            if seq[0] == '^' and seq[-1] == '$': s.addg(seq, why)
            else: raise AssertionError(('short', seq))
    def nexts(s, seq): return tuple(s.idx.get(s.key(seq), ()))

class Round:
    """One round applied to the whole language L (old grams); new grams go to L2 (may be L itself)."""
    def __init__(s, L, out, cache):
        s.L = L; s.out = out; s.cache = cache; s.halts = []; s.prob = []; s.ncont = 0; s.nseg = 0

    def sim(s, body, whole):
        k = (tuple(body), whole)
        if k not in s.cache:
            try: s.cache[k] = absround(list(body), whole)
            except AssertionError as e: s.cache[k] = ('ERR', str(e)[:300])
        return s.cache[k]

    def emit(s, outctx, toks, why):
        """Record grams of outctx + toks; return the new output context."""
        seq = list(outctx) + list(toks)
        if len(seq) >= N or (seq and seq[0] == '^' and seq[-1] == '$'): s.out.rec(seq, why)
        return s.L.key(seq)

    def run(s):
        # state: (okey, outctx, pend, hat, bud)  pend = old tokens read but not emitted, starting at a run boundary
        #   hat: pend starts with '^' (the segment may start at the left end); bud: the budget is pend[1]
        start = (('^',), ('^',), ('^',), True)
        seen = {start}; Q = [start]
        while Q:
            st = Q.pop()
            for nst in s.advance(*st):
                if nst not in seen: seen.add(nst); Q.append(nst)
        return len(seen)

    def cands(s, pend, hat):
        """Possible segment starts in pend: 0 (if not hat: the end of a segment), or i with pend[i-1] a run and
        pend[i] == 'w0' and, if hat, at least one separator between the budget and i."""
        c = [] if hat else [0]
        for i in range(1, len(pend)):
            if pend[i] == 'w0' and isrun(pend[i - 1]):
                if hat:
                    if i >= 3 and h_scan(pend[2:i])[0] >= 1: c.append(i)
                else: c.append(i)
        return c

    def advance(s, okey, outctx, pend, hat):
        out = []
        for t in s.L.nexts(okey if len(okey) else ('^',)):
            p2 = pend + (t,)
            ok2 = s.L.key(list(okey) + [t])
            # where does H find a cursor, from the fallback start?
            h0 = 1 if hat else 0
            seps, ci = h_scan(p2[h0:])
            if ci is None:
                # still passing: emit what is safe (before the latest start with >= 2 separators after it)
                cs = s.cands(p2, hat)
                good = [i for i in cs if h_scan(p2[i:])[0] >= MARGIN]
                oc = outctx; pp = p2; hh = hat
                if good:
                    j = max(good)
                    if j > 0:
                        oc = s.emit_prefix(outctx, p2[:j], hat)
                        pp = p2[j:]; hh = False
                if len(pp) > 40: s.prob.append(('pend', pp)); continue
                out.append((ok2, oc, pp, hh))
                continue
            # a cursor (or the end): choose the segment start
            cs = s.cands(p2, hat)
            good = [i for i in cs if h_scan(p2[i:])[0] >= MARGIN]
            j = max(good) if good else (0 if not hat else 0)
            if j == 0 and hat: seg_hat = True
            else: seg_hat = False
            oc = s.emit_prefix(outctx, p2[:j], hat) if j > 0 else outctx
            seg = p2[j:]
            out += s.segment(ok2, oc, seg, seg_hat, okey_before=None)
        return out

    def emit_prefix(s, outctx, toks, hat):
        """Emit passed tokens; if hat, toks starts with '^' and the budget, which loses a pair."""
        if hat:
            assert toks[0] == '^'
            if len(toks) >= 2 and isrun(toks[1]):
                ds = dec(toks[1])
                # several choices for the budget would split the output context; keep them all by recording,
                # and continue with the first (the rest of the round does not depend on it)
                ctxs = []
                for d in ds:
                    ctxs.append(s.emit(('^',), (d,) + tuple(toks[2:]), ('pass',)))
                if not ds: ctxs.append(s.emit(('^',), tuple(toks[2:]), ('pass',)))
                return ctxs[0] if len(ctxs) == 1 else ('MULTI', tuple(ctxs))
            return s.emit(('^',), tuple(toks[1:]), ('pass',))
        if outctx and outctx[0] == 'MULTI':
            return ('MULTI', tuple(s.emit(c, toks, ('pass',)) for c in outctx[1]))
        return s.emit(outctx, toks, ('pass',))

    def emit_any(s, outctx, toks, why):
        if outctx and outctx[0] == 'MULTI':
            return ('MULTI', tuple(s.emit(c, toks, why) for c in outctx[1]))
        return s.emit(outctx, toks, why)

    def segment(s, okey, outctx, seg, hat, okey_before):
        """seg: old tokens of the segment read so far (ending with the cursor token or '$').  okey: old context
        after seg.  Returns the next transducer states (if the head goes on)."""
        res = []
        stack = [(okey, tuple(seg))]
        while stack:
            ok, W = stack.pop()
            whole = W[-1] == '$'
            body = list(W[1:]) if hat else [50] + list(W)
            if whole: body = body[:-1]
            r = s.sim(body, whole)
            s.nseg += 1
            if type(r) is tuple and r and r[0] == 'ERR': s.prob.append(('ERR', W, r[1])); continue
            if r == 'needA' and isrun(W[-1]):
                r2 = s.sim(body + ST, True)
                good = type(r2) is set and 'HALT' not in r2
                xs = []
                if good:
                    for x in r2:
                        x = list(x)
                        if x[-len(ST):] != STR: good = False; break
                        x = x[:-len(ST)]
                        if not hat:
                            if not (x and x[0] == 'O' and x[1:3] == list(W[:2])): good = False; break
                            x = x[1:]
                        xs.append(x)
                if good:
                    s.ncont += 1
                    # read on until a segment start with two separators after it and no cursor; a cursor (or the
                    # end) before that means the next change touches this one: then the segment grows instead
                    def look(o, P):
                        cs = [i for i in range(len(P)) if P[i] == 'w0' and (i == 0 or isrun(P[i - 1]))]
                        for i in cs:
                            if h_scan(P[i:])[0] >= MARGIN:
                                for x in xs:
                                    oc = s.emit_any(outctx, x + list(P[:i]), ('seg', W))
                                    res.append((o, oc, tuple(P[i:]), False))
                                return
                        for t in s.L.nexts(o):
                            P2 = P + [t]; o2 = s.L.key(list(o) + [t])
                            if t == '$' or h_scan(P2)[1] is not None:
                                stack.append((o2, tuple(W) + tuple(P2)))
                            else: look(o2, P2)
                    look(ok, [])
                    continue
            if r in ('need', 'needA'):
                if whole or len(W) > MAXW: s.prob.append(('need', W)); continue
                for t in s.L.nexts(ok): stack.append((s.L.key(list(ok) + [t]), W + (t,)))
                continue
            # the head turned back: the round ends here
            fine = True; xs = []
            for x in r:
                if x == 'HALT': s.halts.append(W); fine = False; break
                x = list(x)
                if not hat:
                    if not (x and x[0] == 'O' and x[1:3] == list(W[:2])): s.prob.append(('reach', W, x)); fine = False; break
                    x = x[1:]
                if not whole and (len(x) < 2 or x[-2:] != list(W[-2:])): fine = False; break
                xs.append(x)
            if not fine:
                if r and 'HALT' in r: continue
                if whole or len(W) > MAXW: s.prob.append(('tail', W)); continue
                for t in s.L.nexts(ok): stack.append((s.L.key(list(ok) + [t]), W + (t,)))
                continue
            for x in xs:
                pre = x
                if whole:
                    s.emit_any(outctx, pre + ['$'], ('end', W)); continue
                # the rest is unchanged: grams across the junction need N-2 more old tokens
                def dfs(o, more, k):
                    if k == 0:
                        s.emit_any(outctx, pre + more, ('end', W)); return
                    for t in s.L.nexts(o):
                        if t == '$': s.emit_any(outctx, pre + more + ['$'], ('end', W))
                        else: dfs(s.L.key(list(o) + [t]), more + [t], k - 1)
                dfs(ok, [], N - 2)
        return res

def cut(L):
    for g in list(L.G):
        if g[0] == '^' and len(g) > 1 and isrun(g[1]):
            if g[-1] == '$' or len(g) < N: L.rec(('^',) + g[2:], ('cut', g))
            else:
                for t in L.nexts(list(g)): L.rec(('^',) + g[2:] + (t,), ('cut', g))

def init(R):
    from tok import Sim
    sim = Sim(); sim.run(max_rounds=R)
    return ['^'] + [ab(x) if type(x) is int else x for x in toks_of(sim.toks)] + ['$']

if __name__ == '__main__':
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    L = Lang(); t0 = init(R); print('init', ' '.join(map(str, t0))[:300]); L.rec(t0, 'init')
    cache = {}; it = 0
    while True:
        it += 1; a = time.time(); L.new = 0
        rd = Round(L, L, cache); ns = rd.run(); cut(L)
        print(f'iter {it}: {len(L.G)} grams (+{L.new}), {ns} states, {rd.nseg} segment sims, {rd.ncont} goes-on, '
              f'{len(rd.halts)} halts, {len(L.bad)} bad, {len(rd.prob)} problems, {time.time()-a:.0f}s', flush=True)
        if rd.halts: print('HALT', rd.halts[:3])
        if L.bad: print('BAD', L.bad[:3])
        if rd.prob: print('PROB', rd.prob[:3])
        if rd.halts or L.new == 0 or it > 400: break
    import pickle; pickle.dump((L.G, L.par), open(f'clo3_N{N}_K{K}.pkl', 'wb'))
