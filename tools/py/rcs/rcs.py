"""Rule-level closed sets: a generic closure search whose steps are symbolic runs (shift rules and single steps of
`bbtools.symtm`, the same moves the Lean rule files are proved with) between checkpoints, over tapes written as runs
of chosen words with abstract counts.

Leads-50 (7 Dec 2026) item 35.  Generalises `holdouts/1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB/py/closure.py`,
which did this for one machine with the words 10, 11, 00 and a machine-specific checkpoint.

Abstract configuration  (L, q, R):  L and R are tuples of items in tape order, L[0] == '$' or R[-1] == '$' when that
side reaches the blank end; the head is in state q on the first cell of R.  An item is
    ('s', '0110')        literal cells
    (w, c)               a run of the word w (a string of the word list), c an int (exact, >= RUNMIN copies)
    (w, ('ge', m))       a run of the word w with m + P*v copies for some v >= 0 ("at least m, = m mod P")
Beyond the window (RAD items a side) the tape is any word whose N-grams of items are in the recorded gram sets.

Step: from a checkpoint the configuration is run symbolically (large counts as variables, `symtm` shift rules
across runs) to the next checkpoint (a state, optionally with the symbol read: CHECK="E0,A1"); a count that may be 0
is split (m -> exact m | at least m+P); touching the far tape extends the window by every recorded gram.
The result is re-read into items (literals scanned for runs of the words, counts widened: exact below T, else
"T + (c - T) mod P"), long literals are cut into pieces of at most LITMAX cells, and items pushed out of the
window are recorded as grams.

The set is closed when the queue is empty; then every configuration of the run from the start configuration is
covered (the usual NGramCPS argument, with the symbolic runs as steps), and no halt was met, so the machine does not
halt.  `check(...)` re-verifies a saved set independently of the search order.

usage:  python3 rcs.py MACHINE [key=value ...]
  words=10,11,00   P=3  T=8  RUNMIN=3  N=4  RAD=10  CHECK=E  LITMAX=8  SEED=1e6  EVERY=1  MAXPROC=1e6
  MAXMOVES=20000   OUT=file.json (save the closed set)   ALLFAIL=1 (collect every failure, do not stop at the first)
"""
import json
import os
import re
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from bbtools.machine import Machine, STATES  # noqa: E402
from bbtools.symtm import (Config, Rep, Lin, Blank, Ctx, TouchContext, NeedSplit, Halted,  # noqa: E402
                           step as sstep, try_cross, try_rotate)


class Fail(Exception):
    pass


def ge(m):
    return ('ge', m)


class Spec:
    def __init__(self, machine, words=('10', '11', '00'), P=3, T=8, RUNMIN=3, N=4, RAD=10, CHECK='', LITMAX=8,
                 MAXMOVES=20000):
        self.text = machine
        self.M = Machine.parse(machine)
        self.words = list(words)
        self.P, self.T, self.RUNMIN, self.N, self.RAD = P, T, RUNMIN, N, RAD
        self.LITMAX, self.MAXMOVES = LITMAX, MAXMOVES
        assert RUNMIN <= T and N >= 2 and RAD >= N
        self.rx = re.compile('|'.join('(?:%s){%d,}' % (re.escape(w), RUNMIN) for w in self.words))
        self.checks = []
        for c in (CHECK.split(',') if CHECK else []):
            self.checks.append((STATES.index(c[0]), int(c[1]) if len(c) > 1 else None))
        self.zero_words = set(w for w in self.words if set(w) == {'0'})

    # ------------------------------------------------ checkpoints
    def ischeck(self, c):
        if not self.checks:
            return True
        for q, s in self.checks:
            if c.state != q:
                continue
            if s is None:
                return True
            f = first_cell(c.right)
            if f == s:
                return True
        return False

    # ------------------------------------------------ items <-> symtm tokens
    def to_tokens(self, items, varbase, env):
        out = []
        for i, it in enumerate(items):
            if it == '$':
                continue
            if it[0] == 's':
                out.extend(int(ch) for ch in it[1])
                continue
            w, c = it
            word = tuple(int(ch) for ch in w)
            if isinstance(c, int):
                out.append(Rep(word, Lin(c)))
            else:
                v = '%s%d' % (varbase, i)
                env[v] = i
                out.append(Rep(word, self.P * Lin(v) + c[1]))
        return out

    def tok_items(self, toks):
        """symbolic tokens -> raw items (literal strings / (w, int | ge))"""
        out = []
        P = self.P
        for t in toks:
            if isinstance(t, int):
                out.append(('s', str(t)))
                continue
            if not isinstance(t, Rep):
                raise Fail('token %r' % (t,))
            ws = ''.join(map(str, t.word))
            n = t.n
            if n.is_const():
                out.append(('s', ws * n.k))
                continue
            if any(a < 0 for a in n.c.values()) or n.k < 0:
                raise Fail('negative count %r' % (t,))
            # n = k + sum a_i v_i, a_i > 0: the set of values is contained in k + g N, g = gcd(a_i); keep it if P | g
            g = 0
            for a in n.c.values():
                g = _gcd(g, a)
            if g % P:
                raise Fail('coefficient %r' % (t,))
            out.extend(self.word_run(ws, n.k, t))
        return out

    def word_run(self, ws, m, t):
        """(ws)^(m + P v) as items over the word list (P | coefficient checked by the caller)"""
        if ws in self.words:
            return [(ws, ge(m))]
        for u in self.words:
            if len(ws) % len(u) == 0 and u * (len(ws) // len(u)) == ws:
                return [(u, ge(m * (len(ws) // len(u))))]  # k (m + P v) = k m + P (k v)
        # ws = x y with y x = u^k: (x y)^n = x (y x)^(n-1) y = x u^(k(n-1)) y, needs n >= 1
        for u in self.words:
            if len(ws) % len(u):
                continue
            k = len(ws) // len(u)
            for j in range(1, len(ws)):
                x, y = ws[:j], ws[j:]
                if y + x == u * k:
                    if m < 1:
                        raise NeedSplit(t)
                    return [('s', x), (u, ge(k * (m - 1))), ('s', y)]
        raise Fail('word %s not in the word list' % ws)

    def canon(self, raw):
        """merge literals, extract runs, absorb copies, widen counts, cut long literals"""
        T, P, RUNMIN = self.T, self.P, self.RUNMIN
        res = []
        for it in raw:
            if it[0] == 's':
                if not it[1]:
                    continue
                if res and res[-1][0] == 's':
                    res[-1] = ('s', res[-1][1] + it[1])
                    continue
            res.append(it)
        out = []
        for it in res:
            if it[0] == 's':
                s = it[1]
                pos = 0
                for mm in self.rx.finditer(s):
                    if mm.start() > pos:
                        out.append(('s', s[pos:mm.start()]))
                    x = mm.group(0)
                    w = next(u for u in self.words if x == u * (len(x) // len(u)))
                    out.append((w, len(x) // len(w)))
                    pos = mm.end()
                if pos < len(s):
                    out.append(('s', s[pos:]))
            else:
                out.append(it)
        ch = True
        while ch:
            ch = False
            for i in range(len(out) - 1):
                a, b = out[i], out[i + 1]
                if a[0] != 's' and a[0] == b[0]:
                    out[i:i + 2] = [(a[0], addc(a[1], b[1]))]
                    ch = True
                    break
                if a[0] == 's' and b[0] == 's':
                    out[i:i + 2] = [('s', a[1] + b[1])]
                    ch = True
                    break
                if a[0] == 's' and b[0] != 's' and a[1].endswith(b[0]):
                    lw = len(b[0])
                    out[i:i + 2] = ([('s', a[1][:-lw])] if len(a[1]) > lw else []) + [(b[0], addc(b[1], 1))]
                    ch = True
                    break
                if b[0] == 's' and a[0] != 's' and b[1].startswith(a[0]):
                    lw = len(a[0])
                    out[i:i + 2] = [(a[0], addc(a[1], 1))] + ([('s', b[1][lw:])] if len(b[1]) > lw else [])
                    ch = True
                    break
            if not ch:
                for i, it in enumerate(out):
                    if it[0] != 's' and isinstance(it[1], int) and it[1] < RUNMIN:
                        out[i] = ('s', it[0] * it[1])
                        ch = True
                out = [x for x in out if not (x[0] == 's' and x[1] == '')]
        fin = []
        for it in out:
            if it[0] != 's':
                c = it[1]
                v = c if isinstance(c, int) else c[1]
                if isinstance(c, int):
                    if v >= T:
                        c = ge(T + (v - T) % P)
                elif v >= T + P:
                    c = ge(T + (v - T) % P)
                it = (it[0], c)
                fin.append(it)
            else:
                s = it[1]
                L = self.LITMAX
                if len(s) <= L:
                    fin.append(it)
                else:
                    for j in range(0, len(s), L):
                        fin.append(('s', s[j:j + L]))
        return fin

    # ------------------------------------------------ symbolic run
    def symrun(self, cfg):
        first = True
        M = self.M
        for _ in range(self.MAXMOVES):
            if not first and self.ischeck(cfg):
                return cfg
            first = False
            x = try_cross(M, cfg)
            if x is None:
                c2 = cfg.copy()
                rot = try_rotate(c2)
                if rot is not None:
                    x = try_cross(M, c2)
                    if x is not None:
                        cfg.left, cfg.right, cfg.steps = c2.left, c2.right, c2.steps
                        continue
                sstep(M, cfg)
        raise Fail('long')


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def addc(a, b):
    if isinstance(a, int) and isinstance(b, int):
        return a + b
    lo = lambda c: c if isinstance(c, int) else c[1]  # noqa: E731
    return ge(lo(a) + lo(b))


def first_cell(right):
    for t in right:
        if isinstance(t, int):
            return t
        if isinstance(t, Blank):
            return 0
        if isinstance(t, Rep):
            if t.n.is_zero():
                continue
            if t.n.surely_ge(1):
                return t.word[0]
            return None
        return None
    return None


def show(it):
    if it == '$':
        return '$'
    if it[0] == 's':
        return it[1]
    c = it[1]
    return '(%s)^%s' % (it[0], c if isinstance(c, int) else '%d+' % c[1])


def show_cfg(L, q, R):
    return ' '.join(map(show, L)) + ' ' + STATES[q] + '> ' + ' '.join(map(show, R))


# ---------------------------------------------------------------- the search
class Search:
    def __init__(self, spec):
        self.S = spec
        self.n = spec.N
        self.rad = spec.RAD
        self.seen = set()
        self.queue = []
        self.qi = 0
        self.grams = {'L': set(), 'R': set()}
        self.wait = {'L': {}, 'R': {}}
        self.fails = []
        self.nproc = 0
        self.parent = {}
        self.cur = None
        self.checking = False      # in check mode, add() asserts membership instead of inserting
        self.missing = []

    def add(self, cfg):
        if self.checking:
            if cfg not in self.seen:
                self.missing.append(('cfg', cfg, self.cur))
            return
        if cfg not in self.seen:
            self.seen.add(cfg)
            self.queue.append(cfg)
            self.parent[cfg] = self.cur

    def add_gram(self, side, g):
        if self.checking:
            if g not in self.grams[side]:
                self.missing.append(('gram', side, g, self.cur))
            return
        if g in self.grams[side]:
            return
        self.grams[side].add(g)
        k = g[1:] if side == 'L' else g[:-1]
        for (L, q, R) in self.wait[side].get(k, []):
            if side == 'L':
                self.add(((g[0],) + L, q, R))
            else:
                self.add((L, q, R + (g[-1],)))

    def extend(self, cfg, side):
        L, q, R = cfg
        n1 = self.n - 1
        if side == 'L':
            if L and L[0] == '$':
                raise Fail('touch $ L')
            k = L[:n1]
            if len(k) < n1:
                raise Fail('short L window')
            if not self.checking:
                self.wait['L'].setdefault(k, []).append(cfg)
            for g in list(self.grams['L']):
                if g[1:] == k:
                    self.add(((g[0],) + L, q, R))
        else:
            if R and R[-1] == '$':
                raise Fail('touch $ R')
            k = R[len(R) - n1:]
            if len(k) < n1:
                raise Fail('short R window')
            if not self.checking:
                self.wait['R'].setdefault(k, []).append(cfg)
            for g in list(self.grams['R']):
                if g[:-1] == k:
                    self.add((L, q, R + (g[-1],)))

    def process(self, cfg):
        S = self.S
        L, q, R = cfg
        n1 = self.n - 1
        env = {}
        lt = S.to_tokens(L, 'l', env)
        rt = S.to_tokens(R, 'r', env)
        left = ([Blank()] if L and L[0] == '$' else [Ctx('L')]) + lt
        right = rt + ([Blank()] if R and R[-1] == '$' else [Ctx('R')])
        c = Config(left, q, right)
        fl = 0 if (L and L[0] == '$') else n1
        fr = 0 if (R and R[-1] == '$') else n1
        try:
            e = S.symrun(c)
            el, er = e.left, e.right
            iL = S.canon(S.tok_items(el[1:]))
            iR = S.canon(S.tok_items(er[:-1]))
        except TouchContext as ex:
            a = ex.args[0]
            if isinstance(a, Ctx):
                self.extend(cfg, a.name)
                return
            raise Fail('touch %r' % (a,))
        except NeedSplit as ex:
            rep = ex.args[0]
            vs = rep.n.vars()
            if not vs:
                raise Fail('split on a constant %r' % (rep,))
            v = sorted(vs)[0]
            side, idx = v[0], env[v]
            seq = list(L if side == 'l' else R)
            # an item next to the far tape is part of the gram prefix that links the window to the far tape:
            # never rewrite it in place, extend the window first (rewriting it lost configurations: soundness test)
            if side == 'l' and fl and idx < n1:
                self.extend(cfg, 'L')
                return
            if side == 'r' and fr and idx >= len(R) - n1:
                self.extend(cfg, 'R')
                return
            w, cc = seq[idx]
            m = cc[1]
            for nv in (m, ge(m + S.P)):
                s2 = seq[:]
                s2[idx] = (w, nv)
                if isinstance(nv, int) and nv < S.RUNMIN:
                    s2[idx] = ('s', w * nv)
                    s2 = [x for x in s2 if x != ('s', '')]
                if len(s2) < n1 and not (s2 and s2[0 if side == 'l' else -1] == '$'):
                    # the window would get too short to be extended by grams: extend it first
                    self.extend(cfg, 'L' if side == 'l' else 'R')
                    return
                self.add((tuple(s2), q, R) if side == 'l' else (L, q, tuple(s2)))
            return
        except Halted as ex:
            raise Fail('HALT %s' % ex)
        if fl:
            if not isinstance(el[0], Ctx) or tuple(iL[:fl]) != L[:fl]:
                self.extend(cfg, 'L')
                return
            iL = iL[fl:]
        if fr:
            if not isinstance(er[-1], Ctx) or tuple(iR[len(iR) - fr:]) != R[len(R) - fr:]:
                self.extend(cfg, 'R')
                return
            iR = iR[:len(iR) - fr]
        newL = (('$',) if fl == 0 else L[:fl]) + tuple(iL)
        newR = tuple(iR) + (('$',) if fr == 0 else R[len(R) - fr:])
        if fl == 0:
            nl = list(newL[1:])
            while nl and (nl[0][0] in S.zero_words or (nl[0][0] == 's' and nl[0][1].strip('0') == '')):
                nl.pop(0)
            if nl and nl[0][0] == 's':
                nl[0] = ('s', nl[0][1].lstrip('0'))
            newL = ('$',) + tuple(nl)
        if fr == 0:
            nr = list(newR[:-1])
            while nr and (nr[-1][0] in S.zero_words or (nr[-1][0] == 's' and nr[-1][1].strip('0') == '')):
                nr.pop()
            if nr and nr[-1][0] == 's':
                nr[-1] = ('s', nr[-1][1].rstrip('0'))
            newR = tuple(nr) + ('$',)
        while len(newL) > self.rad and len(newL) >= self.n:
            self.add_gram('L', newL[:self.n])
            newL = newL[1:]
        while len(newR) > self.rad and len(newR) >= self.n:
            self.add_gram('R', newR[-self.n:])
            newR = newR[:-1]
        self.add((newL, e.state, newR))

    def run(self, maxproc=10 ** 7, report=20000, stop_on_fail=True, log=print):
        t0 = time.time()
        while self.qi < len(self.queue) and self.nproc < maxproc:
            cfg = self.queue[self.qi]
            self.qi += 1
            self.nproc += 1
            self.cur = cfg
            try:
                self.process(cfg)
            except Fail as ex:
                self.fails.append((cfg, str(ex)))
                if stop_on_fail:
                    return False
            if self.nproc % report == 0:
                log('proc %d seen %d queue %d grams %d/%d  %.0fs' % (
                    self.nproc, len(self.seen), len(self.queue) - self.qi,
                    len(self.grams['L']), len(self.grams['R']), time.time() - t0))
        return self.qi >= len(self.queue) and not self.fails

    def chain(self, cfg, limit=200):
        ch = []
        c = cfg
        while c is not None and len(ch) < limit:
            ch.append(c)
            c = self.parent.get(c)
        return list(reversed(ch))

    # ------------------------------------------------ certificate
    def save(self, path, start):
        enc = lambda it: it if it == '$' else [it[0], it[1] if not isinstance(it[1], tuple) else list(it[1])]  # noqa
        d = {'machine': self.S.text, 'words': self.S.words, 'P': self.S.P, 'T': self.S.T, 'RUNMIN': self.S.RUNMIN,
             'N': self.S.N, 'RAD': self.S.RAD, 'CHECK': ','.join(STATES[q] + ('' if s is None else str(s))
                                                                for q, s in self.S.checks),
             'LITMAX': self.S.LITMAX, 'MAXMOVES': self.S.MAXMOVES,
             'start': [[enc(x) for x in start[0]], start[1], [enc(x) for x in start[2]]],
             'configs': [[[enc(x) for x in L], q, [enc(x) for x in R]] for (L, q, R) in sorted(self.seen, key=repr)],
             'grams': {s: [[enc(x) for x in g] for g in sorted(self.grams[s], key=repr)] for s in 'LR'}}
        with open(path, 'w') as f:
            json.dump(d, f)


def dec_item(x):
    if x == '$':
        return '$'
    if isinstance(x[1], list):
        return (x[0], tuple(x[1]))
    return (x[0], x[1])


def load_spec(d):
    return Spec(d['machine'], d['words'], d['P'], d['T'], d['RUNMIN'], d['N'], d['RAD'], d['CHECK'], d['LITMAX'],
                d['MAXMOVES'])


def check(path, log=print):
    """Independent re-check of a saved closed set: the start is in the set, every configuration's successors (and
    window extensions) are in the set, every gram it pushes out is in the gram sets, and no step fails or halts."""
    d = json.load(open(path))
    spec = load_spec(d)
    s = Search(spec)
    dc = lambda c: (tuple(dec_item(x) for x in c[0]), c[1], tuple(dec_item(x) for x in c[2]))  # noqa: E731
    s.seen = set(dc(c) for c in d['configs'])
    for side in 'LR':
        s.grams[side] = set(tuple(dec_item(x) for x in g) for g in d['grams'][side])
    s.checking = True
    start = dc(d['start'])
    ok = start in s.seen
    bad = 0
    for cfg in s.seen:
        s.cur = cfg
        try:
            s.process(cfg)
        except Fail as ex:
            bad += 1
            if bad < 5:
                log('FAIL %s :: %s' % (ex, show_cfg(*cfg)))
    for m in s.missing[:5]:
        log('MISSING %r' % (m[:3],))
    res = ok and bad == 0 and not s.missing
    log('check %s: %d configs, %d/%d grams, start in set %s, failures %d, missing %d' % (
        'OK' if res else 'FAILED', len(s.seen), len(s.grams['L']), len(s.grams['R']), ok, bad, len(s.missing)))
    return res


# ---------------------------------------------------------------- seeding from the real run
def seed_from_run(search, steps, every=1, maxwin=None):
    """Run the machine from blank tape; at each checkpoint add the window around the head and the grams of the tape."""
    S = search.S
    M = S.M
    tape = {}
    h = 0
    q = 0
    gl, gr = set(), set()
    k = 0
    lo = hi = 0
    for t in range(int(steps)):
        sym = tape.get(h, 0)
        if t and _is_check_concrete(S, q, sym):
            k += 1
            if k % every == 0:
                ls = ''.join(str(tape.get(i, 0)) for i in range(lo, h)).lstrip('0')
                rs = ''.join(str(tape.get(i, 0)) for i in range(h, hi + 1)).rstrip('0')
                L = ('$',) + tuple(S.canon([('s', ls)]))
                R = tuple(S.canon([('s', rs)])) + ('$',)
                for i in range(len(L) - S.N + 1):
                    gl.add(L[i:i + S.N])
                for i in range(len(R) - S.N + 1):
                    gr.add(R[i:i + S.N])
                Lw = L[max(0, len(L) - search.rad):]
                Rw = R[:search.rad]
                search.add((Lw, q, Rw))
        tr = M.table[q][sym]
        if tr is None:
            return gl, gr, t
        w, dmove, nq = tr
        tape[h] = w
        h += dmove
        q = nq
        lo = min(lo, h)
        hi = max(hi, h)
    return gl, gr, None


def _is_check_concrete(S, q, sym):
    if not S.checks:
        return True
    return any(q == cq and (cs is None or cs == sym) for cq, cs in S.checks)


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    if argv[1] == 'check':
        return 0 if check(argv[2]) else 1
    machine = argv[1]
    kv = dict(a.split('=', 1) for a in argv[2:])
    spec = Spec(machine, kv.get('words', '10,11,00').split(','), int(kv.get('P', 3)), int(kv.get('T', 8)),
                int(kv.get('RUNMIN', 3)), int(kv.get('N', 4)), int(kv.get('RAD', 10)), kv.get('CHECK', ''),
                int(kv.get('LITMAX', 8)), int(float(kv.get('MAXMOVES', 20000))))
    srch = Search(spec)
    start = (('$',), 0, ('$',))
    srch.add(start)
    if 'SEED' in kv:
        gl, gr, halted = seed_from_run(srch, float(kv['SEED']), int(kv.get('EVERY', 1)))
        if halted is not None:
            print('the machine halts after %d steps' % (halted + 1))
            return 0
        srch.grams['L'] |= gl
        srch.grams['R'] |= gr
        print('seeded: configs %d grams %d/%d' % (len(srch.queue), len(gl), len(gr)), flush=True)
    allfail = bool(int(kv.get('ALLFAIL', 0)))
    ok = srch.run(maxproc=int(float(kv.get('MAXPROC', 1e6))), stop_on_fail=not allfail,
                  log=lambda s: print(s, flush=True))
    print('%s proc %d seen %d grams %d/%d' % ('CLOSED' if ok else 'NOT CLOSED', srch.nproc, len(srch.seen),
                                              len(srch.grams['L']), len(srch.grams['R'])))
    if srch.fails:
        cnt = Counter()
        ex = {}
        for cfg, msg in srch.fails:
            k = msg.split(' ')[0] + ' ' + (msg.split(' ')[1] if msg.startswith('HALT') else '')
            cnt[k] += 1
            ex.setdefault(k, cfg)
        for k, v in cnt.most_common(10):
            print('  %d x %s   e.g. %s' % (v, k, show_cfg(*ex[k])[:300]))
        cfg = srch.fails[0][0]
        print('path to the first failure (%s):' % srch.fails[0][1])
        for c in srch.chain(cfg, 40):
            print('   ', show_cfg(*c)[:300])
    if ok and 'OUT' in kv:
        srch.save(kv['OUT'], start)
        print('saved', kv['OUT'])
        check(kv['OUT'])
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
