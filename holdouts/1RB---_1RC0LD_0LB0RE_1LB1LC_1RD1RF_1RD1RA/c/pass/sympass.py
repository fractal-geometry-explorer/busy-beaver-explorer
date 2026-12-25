#!/usr/bin/env python3
"""sympass: one pass of 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA on a left-end tape whose run lengths are variables.

A tape is a list of blocks (word, exponent); an exponent is an integer or a linear formula in integer variables.
The simulator makes exact steps and two kinds of jumps, both justified by induction:
  crossing  the head enters a block w^e (e >= 4) and the mini-run on copies of w shows the same state and the same
            last 3 copies behind the head at the 4th and 5th copy: all e copies are crossed at once;
  loop      the same shape of the whole configuration comes back with exponents changed by constants d; the body is run
            once more with those exponents replaced by fresh variables u, collecting the conditions P(u) it uses; then
            it is applied n times, with P(E), P(E + (n-1) d) and not P(E + n d) (P is linear, so it holds in between).
Whenever a case depends on the variables, the path forks and the case is added to its condition (decided by Z3).
A path ends at the next left-end tape (B reads 0 with nothing but 0s to the left), at a halt, or at an unsafe birth
(D reads 0 in front of 1 1 anywhere but in the episode at the left end).
usage: sympass.py "PATTERN" [CONDITION...] [-v] [-p]     all outcomes of one pass; a = 10, b = 110; "a:x" is a^x with a variable x >= 0,
                                                       "b:3" is b^3; R at the end stands for any cells at
       all, a path that reads it ends as OPEN; conditions are Python/Z3 expressions such as "x>=12" or "x%2==1"
       sympass.py check "PATTERN" [CONDITION...] [N]   also compares N random values of the variables (0..40) with ./one_pass
                                                       (g++ -O2 -o one_pass one_pass.cpp); needs pip install z3-solver
Not a proof by itself: the two jumps are checked by the program as described, the rest is exact stepping and Z3 case splits."""
import itertools, sys
import z3

W_ = [[1, -1], [1, 0], [0, 0], [1, 1], [1, 1], [1, 1]]
MV = [[1, 0], [1, -1], [-1, 1], [-1, -1], [1, 1], [1, 1]]
NS = [[1, -1], [2, 3], [1, 4], [1, 2], [3, 5], [3, 0]]
WORDS = ['10', '01', '110', '101', '011']
EPISODE = '110101001'          # cells left of D at a safe birth, nearest first; then blank
_fresh = itertools.count()
PROGRESS = False

def isint(e): return isinstance(e, int)
def simp(e):
    if isint(e): return e
    e = z3.simplify(e)
    return e.as_long() if z3.is_int_value(e) else e
def add(e, k): return e + k if isint(e) and isint(k) else simp(e + k)
def Z(e): return z3.IntVal(e) if isint(e) else e

_cross = {}
def cross(word, state, outward):
    """mini-run into copies of word (outward order); returns (state, F, V, W, last, need) or None. last: the outcome of the
    last copy could depend on the cells beyond the block (a birth or a left-end event), so it is not crossed; need: with
    this many 1s next to the head on the side it comes from, the first copy would contain a birth"""
    key = (word, state, outward)
    if key in _cross: return _cross[key]
    L = len(word); t = [int(c) for c in word * 7]; pos = 0; s = state; arr = {}; target = 1; mn = 0; res = None; last = False; need = 0
    for _ in range(4000):
        if pos == target * L:
            arr[target] = (s, t[:pos], mn); target += 1; mn = pos
            if target > 6: break
        if pos < 0: break
        r = t[pos]
        if s == 0 and r == 1: break
        c, k = divmod(pos, L)
        if s == 3 and r == 0:                              # a birth inside the block: no jump
            if outward == 1:
                if t[pos + 1] == 1 and t[pos + 2] == 1: break
                if all(x == 1 for x in t[pos + 1:(c + 1) * L][:2]) and L - 1 - k < 2: last = True
            else:
                if all(x == 1 for x in t[max(0, pos - 2):pos]):
                    if pos >= 2: break
                    need = max(need, 2 - pos)
        if s == 1 and r == 0:                              # a left-end event inside the block: no jump
            if outward == 1:
                if not any(t[:pos]): break
            elif not any(t[pos + 1:(c + 1) * L]): last = True
        t[pos] = W_[s][r]; pos += MV[s][r] * outward; s = NS[s][r]; mn = min(mn, pos)
    if len(arr) == 6:
        D = 3; ok = True
        for j in (4, 5):
            (sj, cj, _), (sk, ck, mk) = arr[j], arr[j + 1]
            if sj != sk or mk < (j - D) * L or cj[(j - D) * L:] != ck[(j + 1 - D) * L:] or cj[:(j - D) * L] != ck[:(j - D) * L]: ok = False
        if ok:
            c4, c5 = arr[4][1], arr[5][1]; f = lambda x: ''.join(map(str, x))
            res = (arr[4][0], f(c4[:L]), f(c5[L:2 * L]), f(c4[L:]), last, need)
    _cross[key] = res
    return res

class Open(Exception): pass          # the head reads the unknown rest R
class Branch(Exception):
    def __init__(s, cond): s.cond = cond

class Path:
    def __init__(s, state, left, right, cons, assume=False):
        s.state = state; s.left = left; s.right = right; s.cons = list(cons); s.assume = assume; s.pc = []
        s.solver = z3.Solver(); s.solver.add(*s.cons); s.hist = {}; s.nsteps = 0; s.log = []
    def copy(s):
        p = Path(s.state, [list(i) for i in s.left], [list(i) for i in s.right], s.cons, s.assume)
        p.pc = list(s.pc); p.hist = {k: list(v) for k, v in s.hist.items()}; p.nsteps = s.nsteps; p.log = list(s.log)
        return p
    def snap(s): return (s.state, [list(i) for i in s.left], [list(i) for i in s.right], s.nsteps, len(s.log))
    def fork(s, snap, cond):
        p = Path(snap[0], [list(i) for i in snap[1]], [list(i) for i in snap[2]], s.cons_at_snap + [cond], s.assume)
        p.hist = {k: list(v) for k, v in s.hist.items()}; p.nsteps = snap[3]; p.log = s.log[:snap[4]]
        return p
    def sat(s, cond):
        s.solver.push(); s.solver.add(cond); r = s.solver.check(); s.solver.pop()
        if r == z3.unknown: raise RuntimeError('solver unknown')
        return r == z3.sat
    def learn(s, cond): s.cons.append(cond); s.solver.add(cond)
    def decide(s, cond):
        """truth of cond on this path; forks (or, in assume mode, assumes cond) when it depends on the variables"""
        if isinstance(cond, bool): return cond
        if not s.sat(z3.Not(cond)): return True
        if not s.sat(cond): return False
        if s.assume: s.pc.append(cond); s.learn(cond); return True
        raise Branch(cond)
    # ----- sides: lists far -> near, words in outward order
    def push(s, side, word, e=1):
        if isint(e) and e == 0: return
        if side and side[-1][0] == word: side[-1][1] = add(side[-1][1], e)
        else: side.append([word, e])
        if isint(side[-1][1]) and side[-1][1] == 0: side.pop()
        s.compress(side)
    def lit(s, side, n):
        """the n nearest cells as a string (nearest first) if they are given by integer blocks, else None"""
        out = ''; i = len(side) - 1
        while len(out) < n and i >= 0:
            w, e = side[i]
            if not isint(e): return None
            out += (w * e)[:n - len(out)]; i -= 1
        return out if len(out) == n else None
    def upto(s, side):
        """the cells in front of the rest M, if they are all given by integer blocks"""
        out = ''
        for w, e in reversed(side):
            if w[0] == 'M': return out
            if not isint(e): return None
            out += w * e
        return None
    def drop(s, side, n):
        while n:
            w, e = side[-1]; k = len(w) * e
            if k <= n: side.pop(); n -= k
            else:
                q, r = divmod(n, len(w)); side.pop(); n = 0
                if r == 0: side.append([w, e - q])
                else:
                    if e - q - 1 > 0: side.append([w, e - q - 1])
                    for c in reversed(w[r:]): s.push_raw(side, c)
    def push_raw(s, side, c):
        if side and side[-1][0] == c: side[-1][1] = add(side[-1][1], 1)
        else: side.append([c, 1])
    def compress(s, side): pass
    def canon(s, side):
        """deterministic normal form: the integer stretches are re-parsed into maximal runs of words of 1 to 3 cells"""
        segs = []; cur = ''
        for w, e in reversed(side):                       # near -> far
            if isint(e): cur += w * e
            else: segs.append(cur); segs.append([w, e]); cur = ''
        segs.append(cur)
        out = []                                          # near -> far
        for k, sg in enumerate(segs):
            if not isinstance(sg, str): out.append(sg); continue
            t = sg
            if k > 0:                                     # nearer block
                w = segs[k - 1][0]
                while t.startswith(w): t = t[len(w):]; segs[k - 1][1] = add(segs[k - 1][1], 1)
            if k + 1 < len(segs):                         # farther block
                w = segs[k + 1][0]
                while t.endswith(w): t = t[:len(t) - len(w)]; segs[k + 1][1] = add(segs[k + 1][1], 1)
            i = 0
            while i < len(t):
                best = (1, t[i], 1); m = 1
                while i + m < len(t) and t[i + m] == t[i]: m += 1
                best = (m, t[i], m)
                for p in (2, 3):
                    w = t[i:i + p]
                    if len(w) < p or len(set(w)) == 1: continue
                    m = 1
                    while t.startswith(w, i + m * p): m += 1
                    if m >= 2 and m * p > best[0]: best = (m * p, w, m)
                out.append([best[1], best[2]]); i += best[0]
        res = []
        for w, e in reversed(out):
            if res and res[-1][0] == w: res[-1][1] = add(res[-1][1], e)
            else: res.append([w, e])
        side[:] = res
    def pop(s, side):
        """remove and return the nearest cell (0 beyond the end)"""
        while side:
            w, e = side[-1]
            if isint(e):
                if e == 0: side.pop(); continue
                break
            if s.decide(e >= 1): break
            side.pop()
        if not side: return 0
        w, e = side[-1]
        if w in 'RLQMN': raise Open(w)
        side[-1][1] = add(e, -1)
        if isint(side[-1][1]) and side[-1][1] == 0: side.pop()
        for c in reversed(w[1:]): s.push_raw(side, c)
        return int(w[0])
    def try_cross(s, side, other, outward):
        if not side: return False
        w, e = side[-1]
        if isint(e): return False
        r = cross(w, s.state, outward)
        if r is None: return False
        q, F, V, Wd, last, need = r
        near = s.lit(other, need) if need else ''
        if need and (near is None or set(near) & set('RQLMN') or near == '1' * need): return False      # the first cells could complete a birth
        if not s.decide(e >= 4 + last): return False
        side.pop()
        if last: side.append([w, 1]); e = add(e, -1)                             # the last copy may see what follows the block
        for c in F: s.push(other, c)
        s.push(other, V[::-1], add(e, -4))
        for c in Wd: s.push(other, c)
        s.state = q; s.log.append('cross %s^%s' % (w, e))
        return True
    def blank(s, side):
        for w, e in side:
            if ('1' in w or w in 'LM') and (isint(e) and e > 0 or (not isint(e) and s.decide(e >= 1))): return False
        return True
    def cells(s, side, n):
        """the n nearest cells, forcing them to be literal (may fork)"""
        got = []
        for _ in range(n): got.append(s.pop(side))
        for c in reversed(got): s.push_raw(side, str(c))
        return got
    def step(s):
        """one step or jump; returns None, or ('NEXT' | 'HALT' | 'BIRTH', ...)"""
        st = s.state
        if not (st == 1 and s.nsteps > 0 and s.blank(s.left)) and s.try_cross(s.right, s.left, +1): s.canon(s.left); s.canon(s.right); return None
        r = s.pop(s.right)
        if st == 0 and r == 1: return ('HALT',)
        if st == 1 and r == 0 and s.nsteps > 0 and s.blank(s.left): return ('NEXT', [list(i) for i in s.right])
        if st == 3 and r == 0:
            a, b = s.cells(s.right, 2)
            if a == 1 and b == 1:
                l = s.lit(s.left, len(EPISODE))
                if s.left and s.left[0][0] == 'M' and l is None or l and 'M' in l:       # the recorded rest is too close to decide
                    k = s.upto(s.left)
                    if k is not None and EPISODE.startswith(k): raise Open('M')
                rest_blank = False
                if l is not None and l == EPISODE:
                    save = [list(i) for i in s.left]; s.drop(s.left, len(EPISODE)); rest_blank = s.blank(s.left); s.left = save
                if not rest_blank: return ('BIRTH',)
        wr = W_[st][r]; s.state = NS[st][r]
        if MV[st][r] == 1: s.push(s.left, str(wr))
        else:
            s.push(s.right, str(wr))
            while s.try_cross(s.left, s.right, -1): pass
            c = s.pop(s.left); s.push(s.right, str(c))
        s.canon(s.left); s.canon(s.right)
        return None
    def sig(s): return (s.state, tuple(w for w, e in s.left), tuple(w for w, e in s.right))
    def exps(s): return [e for w, e in s.left] + [e for w, e in s.right]
    def set_exps(s, ex):
        k = len(s.left)
        for i, it in enumerate(s.left): it[1] = ex[i]
        for i, it in enumerate(s.right): it[1] = ex[k + i]

def show(side_right, left=None):
    def f(side, rev):
        items = side[::-1] if not rev else side
        out = []
        for w, e in items:
            ww = w[::-1] if rev else w
            out.append(ww if isint(e) and e == 1 else '(%s)^%s' % (ww, str(e).replace('\n', ' ')))
        return ' '.join(out)
    return (f(left, True) + ' | ' if left is not None else '') + f(side_right, False)

def try_loop(p, maxbody=400):
    """if the current configuration repeats an earlier shape with constant exponent changes twice in a row, verify and apply the loop"""
    sg = p.sig(); ex = p.exps(); h = p.hist.setdefault(sg, [])
    h.append((p.nsteps, ex))
    d = None
    for m in (1, 2, 3):
        if len(h) < 2 * m + 1: break
        (n1, e1), (n2, e2), (n3, e3) = h[-1 - 2 * m], h[-1 - m], h[-1]
        if n3 - n2 != n2 - n1 or n3 - n2 > maxbody: continue
        dd = []
        for a, b, c in zip(e1, e2, e3):
            x, y = simp(Z(b) - Z(a)), simp(Z(c) - Z(b))
            if not (isint(x) and isint(y) and x == y): dd = None; break
            dd.append(x)
        if dd and any(dd): d = dd; break
    if d is None: return False
    # body with fresh variables
    us = [z3.Int('u%d' % next(_fresh)) if di else None for di in d]
    q = p.copy(); q.assume = True; q.pc = []; q.hist = {}; q.nsteps = 1
    q.set_exps([u if u is not None else e for u, e in zip(us, ex)])
    for u in us:
        if u is not None: q.learn(u >= 0)
    def back():
        if q.sig() != sg: return False
        for u, e, di, e0 in zip(us, q.exps(), d, ex):
            want = Z(u) + di if u is not None else Z(e0)
            if q.sat(Z(e) != want): return False
        return True
    q.pc = [u >= 0 for u in us if u is not None]
    try:
        for _ in range(2 * (n3 - n2) + 10):
            if q.step() is not None: return False
            q.nsteps += 1
            if back(): break
        else: return False
    except (Branch, Open, RuntimeError): return False
    # apply n times
    n = z3.Int('n%d' % next(_fresh)); sub0 = [(u, Z(e)) for u, e in zip(us, ex) if u is not None]
    subl = [(u, Z(e) + (n - 1) * di) for u, e, di in zip(us, ex, d) if u is not None]
    subn = [(u, Z(e) + n * di) for u, e, di in zip(us, ex, d) if u is not None]
    P = z3.And(*q.pc) if q.pc else z3.BoolVal(True)
    P0 = z3.substitute(P, *sub0)
    if not p.sat(P0): return False
    if p.sat(z3.Not(P0)): h.pop(); return P0                      # depends on the variables: the caller forks
    conds = [n >= 1, z3.substitute(P, *subl), z3.Not(z3.substitute(P, *subn))]
    if not p.sat(z3.And(*conds)): return False
    for c in conds: p.learn(c)
    p.set_exps([simp(Z(e) + n * di) if di else e for e, di in zip(ex, d)])
    p.left = [i for i in p.left if not (isint(i[1]) and i[1] == 0)]; p.right = [i for i in p.right if not (isint(i[1]) and i[1] == 0)]
    p.hist = {}; p.log.append('loop x%s d=%s' % (n, [x for x in d if x]))
    return True

def run(right, cons, maxsteps=20000, maxpaths=20000, verbose=False, state=None, left=()):
    """right: blocks (word, exponent) from the cell after the head outwards; returns the outcomes [(kind, constraints, image, log)];
    the image is the next left-end tape, or (state, left, right) where an OPEN path stopped"""
    start = Path(1, [], [[w, e] for w, e in reversed(right)], cons)
    if state is None: start.push(start.right, '0')            # the cell under the head
    else: start.state = state; start.left = [[w, e] for w, e in left]; start.nsteps = 1
    stack = [start]; out = []
    while stack:
        p = stack.pop()
        if len(out) + len(stack) > maxpaths: out.append(('BUDGET-PATHS', p.cons, None, p.log)); break
        if getattr(p, 'retry', False): p.retry = False; try_loop(p)
        while True:
            if p.nsteps > maxsteps: out.append(('BUDGET-STEPS', p.cons, None, p.log)); break
            save = p.snap(); p.cons_at_snap = list(p.cons)
            try:
                r = p.step()
            except Open as o:
                out.append(('OPEN', p.cons, (save[0], save[1], save[2]), p.log) if o.args[0] != 'L' else ('LEFT-' + 'ABCDEF'[p.state], p.cons, [list(i) for i in p.right], p.log)); break
            except Branch as b:
                for c in (b.cond, z3.Not(b.cond)): stack.append(p.fork(save, c))
                if PROGRESS: print('  fork at step', p.nsteps, 'on', str(b.cond).replace(chr(10), ' ')[:80], 'stack', len(stack), file=sys.stderr, flush=True)
                break
            if r is not None:
                out.append((r[0], p.cons, r[1] if len(r) > 1 else None, p.log))
                if PROGRESS: print('  outcome', r[0], 'steps', p.nsteps, 'stack', len(stack), [l for l in p.log if l.startswith('loop')][-3:], file=sys.stderr, flush=True)
                break
            p.nsteps += 1
            lp = try_loop(p)
            if lp is not False and lp is not True:
                save = p.snap(); p.cons_at_snap = list(p.cons)
                for c in (lp, z3.Not(lp)):
                    q = p.fork(save, c); q.retry = True; stack.append(q)
                break
            if verbose: print(p.nsteps, 'ABCDEF'[p.state], show(p.right, p.left))
    return out

AB = {'N': 'N', 'a': '10', 'b': '110', '0': '0', '1': '1', 'R': 'R'}
def parse(text):
    """'a:x 0 a b:y a:3 0 a b:c 1' -> blocks and variables (a = 10, b = 110)"""
    blocks = []; vs = {}
    for tok in text.split():
        w, _, e = tok.partition(':')
        if e == '': e = 1
        elif e.lstrip('-').isdigit(): e = int(e)
        else: vs.setdefault(e, z3.Int(e)); e = vs[e]
        blocks.append((AB[w], e))
    return blocks, vs
def concrete(blocks, model):
    out = ''
    for w, e in blocks:
        k = e if isint(e) else model.eval(e, model_completion=True).as_long()
        out += w * k
    return out

import random, subprocess, time
def validate(text,extra=(),N=40,lo=0,hi=40,seed=1):
    blocks,vs=parse(text); cons=[v>=0 for v in vs.values()]+[eval(c,{'z3':z3},vs) for c in extra]
    t=time.time(); outs=run(blocks,cons); t=time.time()-t
    kinds={}
    for o in outs: kinds[o[0]]=kinds.get(o[0],0)+1
    random.seed(seed); bad=0; tested=0; names=sorted(vs)
    tests=[]
    while len(tests)<N:
        val={k:random.randint(lo,hi) for k in names}
        s=z3.Solver(); s.add(*cons); s.add(*[vs[k]==val[k] for k in names])
        if s.check()!=z3.sat: continue
        tests.append(val)
    inp=''; rests=[]
    for val in tests:
        m=z3.Solver(); m.add(*[vs[k]==val[k] for k in names]); m.check(); rest=''.join(random.choice(['10','110','0','1','0','10']) for _ in range(12))+'1'; rests.append(rest); inp+='0'+concrete(blocks,m.model()).replace('R',rest)+'\n'
    exp=subprocess.run(['./one_pass','50000000','1'],input=inp,capture_output=True,text=True).stdout.rstrip('\n').split('\n')
    nopen=0
    for val,e,rest in zip(tests,exp,rests):
        k=e.split('\t')[1].split()
        ecells=''.join(AB[c] for c in (k[1] if len(k)>1 else '')).rstrip('0') if k[0]=='NEXT' else k[0]
        hits=[]
        for kind,pc,img,log in outs:
            s=z3.Solver(); s.add(*pc); s.add(*[vs[k]==val[k] for k in names])
            if s.check()==z3.sat:
                hits.append(kind if img is None or kind == 'OPEN' else concrete([(w,x) for w,x in reversed(img)],s.model()).replace('R',rest).rstrip('0'))
        tested+=1
        if hits==['OPEN']: nopen+=1; continue
        if hits!=[ecells]:
            bad+=1
            if bad<=3: print('  MISMATCH',val,'expected',e[:50],'got',[h[:60] for h in hits])
    print('%-40s %s outcomes %s, %.0fs, %d of %d random counts agree'%(text,list(extra),kinds,t,tested-bad-nopen,tested)+(', %d open'%nopen if nopen else ''))
    return outs
if __name__ == '__main__':
    if sys.argv[1] == 'check':
        validate(sys.argv[2], [c for c in sys.argv[3:] if not c.isdigit()], N=int(sys.argv[-1]) if sys.argv[-1].isdigit() else 40); sys.exit()
    PROGRESS = '-p' in sys.argv
    blocks, vs = parse(sys.argv[1]); cons = [v >= 0 for v in vs.values()]
    for c in sys.argv[2:]:
        if c not in ('-v', '-p'): cons.append(eval(c, {'z3': z3}, vs))
    for kind, pc, img, log in run(blocks, cons, verbose='-v' in sys.argv):
        print(kind, '' if img is None else show(img) if kind != 'OPEN' else 'ABCDEF'[img[0]] + ' ' + show(img[2], img[1]), '\n    if', z3.simplify(z3.And(*pc)) if pc else True)
