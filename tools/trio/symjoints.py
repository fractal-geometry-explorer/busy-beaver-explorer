#!/usr/bin/env python3
"""joints.py on numbers that are never written out: follow the real tape of the third machine through its filling (README.md).

Every count of visits, every length of a block and every value of a block is an exact integer. Those that are too long to
write down have the form (a * 2^K0 + b) / c with small a, b, c (class Big): sums, multiples, quotients and remainders by small
numbers stay in that form, and remainders are exact because 2^K0 mod n is easy. Only two questions need the base-3 digits of
such a number: how many looks wipe it (`wipe`), and what stands above digit m (`top`). They are answered by an oracle: Python
integers for small K0 (tests), `pow3` (pow3.cpp) with all 4*10^10 digits of 2^K0 for the real tape.

usage: symjoints.py test [CASES] [SEED]    shortened tapes (first five that halt): this model, with 2^K0 kept symbolic, against joints.py
       symjoints.py server DIR K N         the answers of pow3 against Python integers
       symjoints.py real DIR K M WIDTHS [split B]     a long block of M digits (real tape: 40722649898) from width K + 2 on, all 9 states of the
                                           counter behind it and 3 lengths of the last block; DIR/digits.K is made by pow3"""
import sys, os, random, collections, copy, subprocess, pickle, re, time
from math import gcd
_a, sys.argv = sys.argv, ['layers.py']
import joints
from joints import DIG, H, Halt, Stuck, BackInD, cyc, visit, push, push_word, LOG
from layers import sched3_runs, bE
sys.argv = _a

class Need(Exception): """a case that this model leaves out"""
G = dict(K0=None, LIM=60, oracle=None)
class Big:
    """(a * 2^K0 + b) / c, an exact integer; a != 0"""
    __slots__ = ('a', 'b', 'c')
    def __init__(s, a, b, c): s.a, s.b, s.c = a, b, c
    def __add__(s, o): return big(s.a * o.c + o.a * s.c, s.b * o.c + o.b * s.c, s.c * o.c) if isinstance(o, Big) else big(s.a, s.b + o * s.c, s.c)
    __radd__ = __add__
    def __neg__(s): return Big(-s.a, -s.b, s.c)
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return -s + o
    def __mul__(s, o):
        if isinstance(o, Big): raise Need('a product of long numbers')
        return big(s.a * o, s.b * o, s.c)
    __rmul__ = __mul__
    def __mod__(s, n):
        if isinstance(n, Big): raise Need('a remainder by a long number')
        q = s.c * n; r = (s.a * pow(2, G['K0'], q) + s.b) % q
        assert r % s.c == 0; return r // s.c
    def __floordiv__(s, n): r = s % n; return big(s.a, s.b - r * s.c, s.c * n)
    def __divmod__(s, n): return s // n, s % n
    def sign(s):
        if s.b.bit_length() + 2 < G['K0']: return 1 if s.a > 0 else -1
        x = s.a * 2 ** G['K0'] + s.b; return (x > 0) - (x < 0)
    def __lt__(s, o): return sgn(s - o) < 0
    def __gt__(s, o): return sgn(s - o) > 0
    def __le__(s, o): return sgn(s - o) <= 0
    def __ge__(s, o): return sgn(s - o) >= 0
    def __eq__(s, o): return isinstance(o, Big) and (s.a, s.b, s.c) == (o.a, o.b, o.c)
    def __hash__(s): return hash((s.a, s.b, s.c))
    def __bool__(s): return True
    def __repr__(s): return f'({s.a}T{s.b:+})/{s.c}'
    def int(s): n = s.a * 2 ** G['K0'] + s.b; assert n % s.c == 0; return n // s.c
def big(a, b, c):
    if a == 0: assert b % c == 0; return b // c
    if b.bit_length() + 60 > G['K0']:           # only in tests: a sum that is no longer than b may be a short number
        x = a * 2 ** G['K0'] + b
        if x.bit_length() < G['K0'] - 40: assert x % c == 0; return x // c
    g = gcd(gcd(a, b), c); return Big(a // g, b // g, c // g)
def sgn(x): return x.sign() if isinstance(x, Big) else (x > 0) - (x < 0)
def two(k): return big(2 ** (k - G['K0']), 0, 1) if G['K0'] is not None and k >= G['K0'] else 2 ** k
def pow3ok(m): return not isinstance(m, Big) and m <= G['LIM']

def top(v, m):
    """v div 3^m"""
    if not isinstance(v, Big): return 0 if isinstance(m, Big) or v.bit_length() < 1.5 * m else v // 3 ** m
    if isinstance(m, Big): return 0
    return v // 3 ** m if pow3ok(m) else G['oracle'].top(v, m)
def looks_step(u): return (2, (u - 1) // 3) if u % 3 == 1 else (1, (u + 10) // 3)
class Block:
    """m digits: parts (u, at, cap) from the bottom, each the number u mod 3^cap (cap None: u is that small) at digit `at`,
    and at most one half-cleared digit, below all of them"""
    def __init__(s, m, parts=(), hole=None): s.m, s.p, s.hole = m, list(parts), hole
    def key(s): return s.m, tuple(s.p), s.hole
    def room(s): return (s.p[1][1] if len(s.p) > 1 else s.m) - s.p[0][1]
    def clean(s):
        """drop zeros, strip factors 3 of the lowest part, join it with the next one when they are near"""
        while s.p:
            u, at, cap = s.p[0]
            if not isinstance(u, Big):
                if cap is not None: u, cap = u - top(u, cap) * 3 ** cap if u.bit_length() >= 1.5 * cap else u, None
                if u == 0: s.p.pop(0); continue
                if u % 3 == 0:
                    t = 0
                    while u % 3 == 0: u //= 3; t += 1
                    at += t
                s.p[0] = (u, at, cap)
                r = s.room()
                if len(s.p) > 1 and (pow3ok(r) or not isinstance(r, Big) and r < 5000 and not isinstance(s.p[1][0], Big)):
                    v, at2, cap2 = s.p.pop(1)
                    s.p[0] = (u + v * 3 ** r, at, None if cap2 is None else cap2 + r); continue
            return
    def add(s, n):
        """n visits in E; returns the carries out of the top"""
        if not n: return 0
        assert s.hole is None and sgn(n) > 0
        s.clean()
        if s.p and not pow3ok(s.p[0][1]) and (isinstance(n, Big) or isinstance(s.p[0][1], Big) or s.p[0][1] > 5000 or isinstance(s.p[0][0], Big)):
            nxt = s.p[0][1]
            if top(n, nxt): raise Need('a carry into a part far above')
            s.p.insert(0, (n, 0, None)); s.clean(); return 0
        u, cap = 0, None
        if s.p: u, at, cap = s.p.pop(0); u = u * 3 ** at; cap = None if cap is None else cap + at
        r = s.p[0][1] if s.p else s.m
        before = top(u, r) if cap is not None else 0
        t = u + n; q = top(t, r) - before
        if s.p and q: raise Need('a carry into a part far above')
        if s.p: s.p.insert(0, (t, 0, cap)); return 0
        if pow3ok(r) or not isinstance(t, Big):
            if q: t = t - top(t, r) * 3 ** r
            cap = None
        elif isinstance(r, Big): cap = None
        else: cap = r
        s.p = [(t, 0, cap)]; s.clean(); return q
    def looks(s, n):
        out = []
        while sgn(n) > 0:
            if s.hole is not None: s.hole = None; n -= 1; continue
            s.clean()
            if not s.p: push(out, 'C', n); break
            u, at, cap = s.p[0]; r = s.room()
            if isinstance(u, Big):
                if n > 1000000:             # wipe it all in one go
                    lim = r if len(s.p) == 1 and not isinstance(r, Big) else None
                    if len(s.p) > 1 and not isinstance(r, Big): raise Need('a long number below another part')
                    cnt, c, pos = G['oracle'].wipe(u, lim)
                    if not n > cnt: raise Need('too few looks for a long number')
                    n -= cnt; s.p.pop(0)
                    if lim is not None and pos == lim: push(out, 'E', c)
                    elif c: s.p.insert(0, (c, at + pos, None))
                    continue
                while u % 3 == 0: u //= 3; at += 1; cap = None if cap is None else cap - 1
            if u == 5 and r > 2:
                j = min(n, r - 2); s.p[0] = (5, at + j, None); n -= j
                continue
            n -= 1; d = u % 3
            if cap is None and not isinstance(u, Big) and not isinstance(r, Big) and len(s.p) == 1:
                # near the top the carry leaves the block
                if d == 1: s.hole = at; u = (u - 1) // 3
                else: u = (u + 10) // 3
                q = top(u, r - 1)
                if q: u -= q * 3 ** (r - 1)
                s.p[0] = (u, at + 1, None)
                if q: push(out, 'E', q)
            else:
                if d == 1: s.hole = at; u = (u - 1) // 3
                else: u = (u + 10) // 3
                s.p[0] = (u, at + 1, None if cap is None else cap - 1)
        return out
    def digit(s, i):
        if s.hole is not None and i == s.hole: return H
        for u, at, cap in reversed(s.p):
            if i >= at: return top(u, i - at) % 3 if cap is None or i - at < cap else 0
        return 0
    def cut(s, c):
        """the lowest c digits as cells, and the block above them"""
        cells = ''.join(DIG[s.digit(q)] for q in range(c)); s.clean()
        hole = s.hole - c if s.hole is not None and s.hole >= c else None
        p = []
        for u, at, cap in s.p:
            if at >= c: p.append((u, at - c, cap))
            else: p.append((u // 3 ** (c - at), 0, None if cap is None else cap - (c - at)))
        b = Block(s.m - c, p, hole); return cells, b
    def drop_top(s):
        d = s.digit(s.m - 1); s.m -= 1
        if s.hole is not None and not s.hole < s.m: s.hole = None
        if s.p:
            u, at, cap = s.p[-1]
            if not at < s.m: s.p.pop()
            elif isinstance(u, Big): s.p[-1] = (u, at, cap if cap is None or isinstance(s.m, Big) else min(cap, s.m - at))
            elif not isinstance(s.m, Big) and u.bit_length() >= 1.5 * (s.m - at): s.p[-1] = (u % 3 ** (s.m - at), at, cap)
        return d
class Tape(joints.Tape):
    def norm(s):
        t = []
        for it in s.t:
            if it[0] == 'w' and not it[1]: continue
            if it[0] == 'b' and it[1].m == 0: continue
            if it[0] == 'w' and t and t[-1][0] == 'w': t[-1][1] += it[1]; continue
            if it[0] == 'b':
                b = it[1]
                while t and t[-1][0] == 'w' and t[-1][1].endswith('0011') and b.m > 40:
                    t[-1][1] = t[-1][1][:-4]; b.p = [(u, at + 1, cap) for u, at, cap in b.p]; b.m += 1
                    if b.hole is not None: b.hole += 1
                if t and t[-1][0] == 'w' and not t[-1][1]: t.pop()
                if t and t[-1][0] == 'b':
                    a = t[-1][1]
                    if b.hole is not None and (a.p or a.hole is not None): raise Need('two blocks join at a hole')
                    if a.p and isinstance(a.p[-1][0], Big) and a.p[-1][2] is None and not isinstance(a.m, Big): raise Need('two blocks join')
                    if b.hole is not None: a.hole = b.hole + a.m
                    a.p += [(u, at + a.m, cap) for u, at, cap in b.p]; a.m = a.m + b.m; continue
            t.append(it)
        s.t = t
    def width(s, stream):
        for _ in range(60):
            keep = copy.deepcopy(s.t)
            try: s.feed(stream); s.norm(); return
            except BackInD as e:
                state, i = e.args; s.t = keep
                w = min(i, len(keep) - 1)
                while w > 0 and not (keep[w][0] == 'w' and keep[w - 1][0] == 'b'): w -= 1
                if w == 0: raise Stuck('the first word is left in ' + state)
                keep[w][1] = DIG[keep[w - 1][1].drop_top()] + keep[w][1]; s.norm()
        raise Stuck('a word keeps sending the head back in ' + state)
    def one(s, p, k, i):
        if i == len(s.t):
            if set(p) == {'C'}: s.t.append(['b', Block(k * len(p))]); return
            if p != 'E': s.t.append(['w', '0' * 12]); s.one(p, k, i); return
            s.t.append(['w', '011'])
            if k > 1: s.one('E', k - 1, i)
            return
        it = s.t[i]
        if it[0] == 'w': return super().one(p, k, i)
        b = it[1]
        if not set(p) <= {'C', 'E'}:
            cells, up = b.cut(b.m if b.m <= 40 else 2)
            s.t[i:i + 1] = [['w', cells], ['b', up]]; s.one(p, k, i); return
        if p == 'C': s.feed(b.looks(k), i + 1); return
        if b.hole is not None:
            j = b.hole; b.hole = None; b.clean()
            up = Block(b.m - j - 1, [(u, at - j - 1, cap) for u, at, cap in b.p])
            new = [['b', Block(j)], ['w', '0000'], ['b', up] if up.m > 40 else ['w', up.cut(up.m)[0]]]
            s.t[i:i + 1] = new; s.one(p, k, i); return
        if p == 'E':
            r = b.add(k); s.feed([('E', r)] if r else [], i + 1); return
        def step():
            o = []
            for c in p:
                if c == 'C': o += b.looks(1)
                elif b.hole is not None: raise Stuck('a mixed pattern meets a hole')
                else:
                    r = b.add(1)
                    if r: o.append(('E', r))
            return o
        def key(): b.clean(); return b.key()
        s.feed(cyc(step, key, k), i + 1)
    def show(s):
        def name(m):
            if isinstance(m, Big): return '~2^(K0%+d)' % ((m.a // m.c).bit_length() - 1) if m.a >= m.c else '~2^(K0-%d)' % ((m.c // m.a).bit_length())
            return str(m) if m < 10 ** 12 else '2^%d' % (m.bit_length() - 1)
        return ' '.join(it[1] if it[0] == 'w' else f'[{name(it[1].m)}{":" + "".join(str(it[1].digit(q)) for q in range(it[1].m)) if it[1].m <= 6 else ""}]' for it in s.t)

class Small:
    """the oracle in Python integers"""
    def top(s, v, m): return v.int() // 3 ** m
    def wipe(s, v, lim):
        """looks that wipe v (its lowest lim digits): (their number, what is carried to digit pos, pos)"""
        v = v.int(); n = pos = c = 0
        if lim is not None: v %= 3 ** lim
        while pos != lim and (v or lim is not None):
            v, d = divmod(v, 3); d += c; pos += 1
            n, c = (n + 2, d // 3) if d % 3 == 1 else (n + 1, d // 3 + 4) if d % 3 == 2 else (n, d // 3)
        return n, c, pos

class Server:
    """the oracle for the real tape: pow3 with all digits of 2^K"""
    def __init__(s, path, K):
        s.p = subprocess.Popen([os.environ.get('POW3', './pow3'), 'serve', path, str(K)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        s.K, s.memo, s.words, s.log = K, {}, {}, []
        assert s.p.stdout.readline().startswith('ready')
    def ask(s, line):
        s.p.stdin.write(line + '\n'); s.p.stdin.flush(); r = s.p.stdout.readline()
        if not r or r.startswith('error'): raise RuntimeError(line + ': ' + r)
        return r.split()
    def form(s, v):
        """v = (A * 2^K + B) / (C * 3^S) with K the server's power, which is raised when A gets long"""
        e = s.K - G['K0']; a, b, c = v.a, v.b, v.c
        if e: g = min(e, (a & -a).bit_length() - 1); a >>= g; b <<= e - g; c <<= e - g
        if a.bit_length() > (61 if a & (2 ** 40 - 1) == 0 else 123):
            if a & (2 ** 40 - 1): raise Need('a sum over many widths')
            s.ask('r 40'); s.K += 40; s.words = {}; return s.form(v)
        S = 0
        while c % 3 == 0: c //= 3; S += 1
        if c.bit_length() > 61 or b.bit_length() > 119: raise Need('a sum over many widths')
        return a, b, c, S
    def wipe(s, v, lim):
        key = v, lim
        if key not in s.memo:
            a, b, c, S = s.form(v); s.memo[key] = tuple(map(int, s.ask(f'w {a} {b} {c} {S} {-1 if lim is None else lim}')))
        return s.memo[key]
    def top(s, v, m):
        key = v, m, 'top'
        if key in s.memo: return s.memo[key]
        a, b, c, S = s.form(v); j = (m + S) // 40; r = (m + S) % 40
        for w in (3, 8, 30, 200):               # the words from number j - w on, and an error of one below them
            h = i = 0
            while True:
                x = s.word(j - w + i)
                if x == 0 and i > w and s.word(j - w + i + 1) == 0: break
                h += x * 3 ** (40 * i); i += 1
            d = c * 3 ** (40 * w + r); lo, hi = (a * h - 1) // d, (a * (h + 1) + 1) // d
            if lo == hi: s.memo[key] = lo; return lo
        raise RuntimeError('top digits not decided')
    def word(s, j):
        if j not in s.words: s.words[j] = int(s.ask(f'h {j}')[0])
        return s.words[j]

def items(t):
    """the start tape of joints.py in this model"""
    out = []
    for kind, x in t.t:
        if kind == 'w': out.append(['w', x]); continue
        v = sum(d * 3 ** q for q, d in x.d.items()); out.append(['b', Block(x.m, [(v, 0, None)] if v else [])])
    return Tape(out)
def test(cases, seed, given=()):
    rng = random.Random(seed); count = collections.Counter(); G['oracle'] = Small(); G['LIM'] = 50
    for case in range(cases + len(given)):
        M, s = given[case] if case < len(given) else (rng.randrange(60, 400), rng.randrange(10 ** 9)); W, t = joints.start(3, M, s); G['K0'] = None; u = items(t)
        G['K0'] = W - 1 - rng.randrange(8)      # all numbers this long are kept as Big from here on
        for k in range(W, W + 52):
            a = b = None
            try: t.width(sched3_runs(2 ** k)); a = t.show()
            except Halt: a = 'halt'
            except Stuck as e: a = 'stuck'
            try: u.width(sched3_runs(two(k))); b = 'ok'
            except Halt: b = 'halt'
            except Stuck as e: b = 'stuck'
            except Need as e: count['left out: ' + str(e)] += 1; break
            if b == 'ok':
                v = Tape([[x, y if x == 'w' else plain(y)] for x, y in u.t]); b = v.show(); w = v.cells2(); assert w == cells2(t), (M, s, k, a, b)
            assert a == b, (M, s, k - W, a, b)
            if a in ('halt', 'stuck'): count[a] += 1; break
        else: count['52 widths equal'] += 1
    print(dict(count))
def brief(t):
    """everything but the length of the last block, which only says how often the tape has been wiped"""
    out = []
    for kind, x in t.t:
        if kind == 'b': x.clean()
        out.append(x if kind == 'w' else x.key())
    if t.t[-1][0] == 'b': m, p, h = out[-1]; out[-1] = ('last', tuple(p), h)
    return tuple(out)
def settled(t):
    big = [x for kind, x in t.t if kind == 'b' and x.m > 40]
    return (len(big) >= 3 and [kind for kind, _ in t.t[-5:]] == list('bwbwb') and t.t[-2][1] == t.t[-4][1] == '011' and
            t.t[-3][1].m <= 3 and t.t[-5][1].m > 40)
def follow(folder, K, M, widths, log, branch=None):
    """the third machine with a long block of M digits, from width K + 2: 9 states of the counter and 3 lengths of the last block.
    The exact length of the last block is not known. It matters once that block has become the next long one: the looks behind it
    are then fewer by its length, and the 4-digit counter there sees them modulo 81. So at width `branch` (before that) the run
    is split into 81 runs with 0 to 80 more digits; a run that comes to a counter of at most 3 digits (`settled`) is done."""
    ck = os.path.join(os.environ['LR_CKPT'], 'state.pickle') if 'LR_CKPT' in os.environ else None    # for tools/longrun
    if not os.path.exists(f'{folder}/digits.{K}'):
        os.makedirs(folder, exist_ok=True); subprocess.run([os.environ.get('POW3', './pow3'), 'build', folder, str(K)], check=True)
    lines = []; saved = 0
    def say(*x): lines.append(' '.join(map(str, x))); print(lines[-1], file=log, flush=True)
    oracle = Server(f'{folder}/digits.{K}', K); G.update(K0=K, oracle=oracle, LIM=min(5000, M // 4)); N = two(K + 2); runs = {}
    for c in range(9):
        for part in (20, 100, 800):
            t = Tape([['w', '011' * 6], ['b', Block(M, [(8 * (bE(two(K + 1)) // 81), 0, None)])], ['w', '011'],
                      ['b', Block(2, [(c, 0, None)] if c else [])], ['w', '011'], ['b', Block(part * N // 1000)]])
            runs[c, part] = t
    end = {}; first = K + 2
    if ck and os.path.exists(ck): first, runs, end, lines = pickle.load(open(ck, 'rb')); say('go on at', first)
    for k in range(first, K + 2 + widths):
        if k == branch:
            assert len(runs) == 1; (key, t), = runs.items(); say(k, 'split into 81', t.show()); runs = {}
            for j in range(81): runs[j] = copy.deepcopy(t); runs[j].t[-1][1].m += j
        for key, t in list(runs.items()):
            try: t.width(sched3_runs(two(k)))
            except Halt as e: end[key] = k, 'HALT ' + str(e)
            except (Stuck, Need) as e: end[key] = k, 'given up: ' + str(e)
            if key in end: say(k, 'start', key, *end[key]); del runs[key]
        forms = collections.defaultdict(list)
        for key, t in runs.items(): forms[brief(t)].append(key)
        if branch and k >= branch:
            for key, t in list(runs.items()):
                if k > branch + 5 and settled(t): end[key] = k, 'settled: ' + t.show(); say(k, 'run', key, *end[key][1:]); del runs[key]
            shapes = collections.Counter(re.sub(r'\[(\d+)\]', lambda m: m[0] if len(m[1]) < 8 else '[L]', re.sub(r':\w+\]', ']', re.sub(r'~2[^]]*', 'L', t.show()))) for t in runs.values())
            say(k, 'open', len(runs), dict(shapes)); forms = {}
        # equal tapes with nearly the same last block go on as one
        for keys in forms.values():
            L = {key: runs[key].t[-1][1].m for key in keys if runs[key].t[-1][0] == 'b'}
            for key in keys[1:]:
                if key in L and keys[0] in L and abs_(L[key] - L[keys[0]]) * 10 ** 9 < L[key]: del runs[key]
        for keys in forms.values():
            for key in keys:
                if key in runs: say(k, len(forms), 'forms;', key, runs[key].show(), 'SETTLED' if settled(runs[key]) else '')
        if ck and (time.time() - saved > 60 or not runs or k == K + 1 + widths):
            with open(ck + '.tmp', 'wb') as f: pickle.dump((k + 1, runs, end, lines), f)
            os.replace(ck + '.tmp', ck); saved = time.time()
        if not runs: break
    if ck:
        with open(os.path.join(os.path.dirname(ck), 'run.log.tmp'), 'w') as f: f.write('\n'.join(lines) + '\n')
        os.replace(os.path.join(os.path.dirname(ck), 'run.log.tmp'), os.path.join(os.path.dirname(ck), 'run.log'))
    return runs, end
def abs_(x): return x if sgn(x) >= 0 else -x
def num(x): return x.int() if isinstance(x, Big) else x
def plain(b): return Block(num(b.m), [(num(u), num(at), num(cap) if cap is not None else None) for u, at, cap in b.p], num(b.hole) if b.hole is not None else None)
def cells2(t):
    """a tape of joints.py: words, and blocks as (length, digits)"""
    return [x if k == 'w' else (x.m, {q: d for q, d in x.d.items()}) for k, x in t.t]
def sym2(s):
    out = []
    for k, x in s.t:
        if k == 'w': out.append(x); continue
        d = {} if x.hole is None else {x.hole: H}
        for u, at, cap in x.p:
            if cap is not None: u %= 3 ** cap
            q = at
            while u:
                if u % 3: d[q] = u % 3
                u //= 3; q += 1
        out.append((x.m, d))
    return out
Tape.cells2 = sym2
if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    if sys.argv[1] == 'server':                 # the server against Python integers, on a power that both can do
        rng = random.Random(1); K = int(sys.argv[3]); S = Server(f'{sys.argv[2]}/digits.{K}', K); G.update(K0=K, oracle=S, LIM=5000)
        n = 0
        for i in range(int(sys.argv[4])):
            v = big(rng.randrange(1, 2 ** rng.choice([19, 80])) << i // 4 + rng.randrange(8), rng.randrange(-10 ** 20, 10 ** 20), 1) // rng.choice([1, 2, 7, 81, 3 ** 9 * 14, 3 ** 7 * 40, 9 * 13 * 64])
            L = int(v.int().bit_length() / LOG); lim = rng.choice([None, L - rng.randrange(60), L + rng.randrange(60), rng.randrange(1, L)])
            a = S.wipe(v, lim); b = Small().wipe(v, lim)
            if lim is None:                     # carry c at digit pos is the same as fewer digits further up
                while b[2] < a[2]: d = b[1]; b = (b[0] + (2 if d % 3 == 1 else d % 3 == 2), d // 3 + 4 * (d % 3 == 2), b[2] + 1)
            assert a == b, (v, lim, a, b); m = L - rng.randrange(300); assert S.top(v, m) == Small().top(v, m); n += 1
        print(n, 'questions answered alike, last power 2^%d' % S.K); sys.exit()
    if sys.argv[1] == 'real': follow(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.stdout, int(sys.argv[sys.argv.index('split') + 1]) if 'split' in sys.argv else None); sys.exit()
    if sys.argv[1] == 'test': test(int((sys.argv + [40])[2]), int((sys.argv + [0, 1])[3]), [(217, 0), (217, 1), (217, 2), (217, 3), (248, 2)]); sys.exit()
