"""The cursor core, one whole run crossing at a time: births.py makes a reorganisation of the list of runs a few
operations, whatever the size of its numbers.

At a round start (core state A at the left end; README, "The list and its cursors") the tape is a first run m and then
elements (w, n): w is '|' (a separator 00110) or a cell word (a cursor), followed by the run (01)^n.  Operations:

    fast_cross    the cursor crosses whole runs by the law of lean/Crossing.lean (`cross_run`); over a periodic
                  stretch of runs all periods the budget pays for are done at once (`cross_list` says this is exact)
    walk          double rounds inside a run (`walk`, `first_walk`)
    step          without a cursor: all rounds but the last few at once (`end_rounds`)
    explicit      one round with the exact simulator engine.py on the part of the tape near the cursor; the chain of
                  runs before the cursor is skipped (`round`).  Used for births, collisions and short runs.  If the head
                  leaves that part, long periodic stretches are cut to 5, 6 and 7 copies; the three results must
                  differ by one equal block each, and the rest is filled in (`block_window`; checked by `check`, not
                  proved)

The step count kept is a lower bound (4 steps per pair of the first run and the chain in every round).

usage: python3 births.py run MACHINE [SECONDS] [PRINT_EVERY]   run from blank tape; prints the state every so many births
       python3 births.py check [MACHINE ...] [ROUNDS=6000]     against engine.py, the tape after every operation
       python3 births.py check6 [STEPS=2e12]                   this machine against skip6.py, every tape without a cursor
       python3 births.py regimes [N=12]                        this machine: the first N tapes without a cursor
       python3 births.py shadow [N=120]                        this machine against 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---
MACHINE: a TNF name from CORE below, or `all`.
"""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py'))
import engine
from tok import norm, PEng, Need

THIS = '1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---'
# the 12 open holdouts on the core's tables: (what state E does on 0, start state), both in the core's letters
CORE = {
    '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---': ('1RB', 'A'),
    '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---': ('1RB', 'B'),
    '1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---': ('1RB', 'C'),
    '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---': ('1LC', 'A'),
    '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---': ('1LC', 'B'),
    '1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---': ('1LC', 'C'),
    THIS: ('1LC', 'D'),
    '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---': ('1RD', 'A'),
    '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---': ('1RD', 'B'),
    '1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---': ('1RD', 'C'),
    '1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---': ('1RD', 'D'),
    '1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB': ('1RD', 'E'),
}


def insertion(A2, A1, maxlen=400):
    """A2 = A1 with one block inserted: (s, block) with s as small as possible; None if not."""
    lv = len(A2) - len(A1)
    if lv <= 0 or lv > maxlen: return None
    n1 = len(A1); l = 0
    while l < n1 and A2[l] == A1[l]: l += 1
    r = 0
    while r < n1 and A2[-1 - r] == A1[-1 - r]: r += 1
    s = n1 - r
    if s > l: return None
    return (s, A2[s:s + lv])


def set_e0(e0): engine.T[('E', 0)] = (1, 1 if e0[1] == 'R' else -1, e0[2])

def cross(mode, n):
    """whole run n >= 1 crossed by the cursor: (new run, next mode, rounds)"""
    if mode == 'A': return (3*n, 'B', n+1) if n & 1 else (3*n+4, 'A', n+2)
    return (3*n+8, 'A', n+3) if n & 1 else (3*n+4, 'B', n+2)

class Halt(Exception): pass

class Stack:
    """list of blocks [tuple, count]; end of list is near the cursor.  Tuples are stored in tape order."""
    def __init__(s, left): s.b = []; s.left = left     # left: tape order = list order; else reversed
    def push(s, x, c=1):
        """x: tuple of elements in tape order"""
        if c <= 0 or not x: return
        b = s.b
        if b and b[-1][0] == x: b[-1] = (x, b[-1][1] + c); s.fix(); return
        b.append((x, c)); s.fix()
    def fix(s):
        b = s.b
        # singles tuple merging into the block before: ... (P,c),(p1),(p2).. -> (P,c+1)
        for p in (2, 3, 4):
            if len(b) > p and len(b[-p-1][0]) == p and all(len(x[0]) == 1 and x[1] == 1 for x in b[-p:]):
                t = tuple(x[0][0] for x in (b[-p:] if s.left else reversed(b[-p:])))
                if t == b[-p-1][0]:
                    del b[-p:]; b[-1] = (t, b[-1][1] + 1); s.fix(); return
            if len(b) >= 2*p and all(len(x[0]) == 1 and x[1] == 1 for x in b[-2*p:]):
                q = b[-2*p:] if s.left else b[-2*p:][::-1]
                t = tuple(x[0][0] for x in q)
                if t[:p] == t[p:]:
                    del b[-2*p:]; b.append((t[:p], 2)); s.fix(); return
    def pop(s):
        """the element nearest the cursor"""
        x, c = s.b.pop()
        if c > 1: s.b.append((x, c-1))
        if len(x) == 1: return x[0]
        if s.left:
            for e in x[:-1]: s.b.append(((e,), 1))
            return x[-1]
        for e in reversed(x[1:]): s.b.append(((e,), 1))
        return x[0]
    def __bool__(s): return bool(s.b)
    def peek(s):
        x = s.b[-1][0]; return x[-1] if s.left else x[0]

def totoks(m, els):
    t = [[m]] if m else []
    for w, n in els:
        if w == '|': t += [0, [1], 1, 0]
        else: t += [int(c) for c in w]
        if n: t.append([n])
    return t

def parse(R):
    """engine R stack -> (m, elements)"""
    segs = []
    for x in reversed(R):
        if type(x) is list and x[0] > 2:
            if segs and type(segs[-1]) is int: segs[-1] += x[0]
            else: segs.append(x[0])
            continue
        x = '01'*x[0] if type(x) is list else str(x)
        if segs and type(segs[-1]) is str: segs[-1] += x
        else: segs.append(x)
    t = engine.tokens(segs)
    m = 0; els = []; i = 0
    if t and t[0].isdigit(): m = int(t[0]); i = 1
    while i < len(t):
        w = t[i].strip('"'); n = 0; i += 1
        if i < len(t) and t[i].isdigit(): n = int(t[i]); i += 1
        els.append((w, n))
    return m, els

class Sim:
    def __init__(s, start=None, m=None, els=None):
        s.rounds = 0; s.births = 0; s.steps = 0; s.ops = 0; s.words = {}; s.n1111 = 0; s.last1111 = None
        s.L = Stack(True); s.R = Stack(False); s.SL = 0; s.pure = False; s.npure = 0
        if start:
            e = engine.Eng(); e.st = start
            if not e.run_event(): raise Halt()
            m, els = parse(e.R); s.rounds = 1; s.steps = e.steps
        s.m = m; s.setR(els)
    def setR(s, els):
        for e in reversed(els): s.R.push((e,))
        s.toL()
    def pushL(s, x, c=1):
        s.L.push(x, c); s.SL += c*sum(e[1] for e in x)
    def toL(s):
        R = s.R.b
        while R:
            x, c = R[-1]
            if all(w == '|' and n >= 2 for w, n in x): R.pop(); s.pushL(x, c); continue
            if x[0][0] == '|' and x[0][1] >= 2: s.pushL((s.R.pop(),)); continue
            break
    def add(s, r, mend=None):
        """r rounds, the first run at least mend during them.  s.steps is a lower bound: in a round the head crosses
        the first run and the whole chain twice, 4 steps per pair."""
        s.rounds += r
        s.steps += 4*r*((s.m if mend is None else mend) + s.SL)
    # -- one explicit round
    def window(s, k):
        """first k elements of R (tape order), rest blocks; whole?"""
        out = []; R = s.R
        while R and (len(out) < k or out[-1][1] < 1): out.append(R.pop())
        return out, not R
    def run(s, m, els, whole):
        e = PEng(); e.whole = whole
        for x in reversed(norm(totoks(m, els))): e.R.append([x[0]] if type(x) is list else x)
        ok = e.run_event()
        if not ok: raise Halt()
        s.check1111(m, els)
        return parse(e.R)
    def check1111(s, m, els):
        for i, (w, n) in enumerate(els):
            if '1111' in w or (w.startswith('111') and (i == 0 and m or i and els[i-1][1])):
                s.n1111 += 1; s.last1111 = (s.rounds, els[max(0, i-2):i+2])
            if w != '|' and n == 0 and i+1 < len(els) and els[i+1][0] == '|':
                if w not in s.words: s.words[w] = (s.births, s.rounds)
    def explicit(s):
        """one round.  The chain before the cursor is skipped (lean/CoreSeps.lean); if the head goes far beyond the
        cursor, long periodic stretches are capped (block_window)."""
        s.ops += 1; s.add(1, 0)
        birth = s.m == 0
        if birth: s.births += 1
        L = s.L; head = []; mid = None
        last = L.pop() if L else None
        if birth and last:
            first = []
            fr = s.popfront(2)
            head = fr
            mid = list(L.b) if len(fr) == 2 else []
            L.b = []
        pre = head + ([last] if last else [])
        try: m2, e2 = s.small_window(pre)
        except Need: m2, e2 = s.block_window(pre)
        if last: s.SL -= last[1]
        # e2: pieces (tuple, count) in tape order
        if not birth:
            if L: assert m2 == s.m-1 and e2[0][0][0][0] == '|', (m2, s.m, e2[:4])
            s.m = m2
        else:
            s.m = m2; s.SL = 0
            if mid:
                assert all(c == 1 and len(x) == 1 for x, c in e2[:2]) and e2[1][0][0] == head[1] and e2[0][0][0][0] != '|', (e2[:4], head)
                h2 = e2[:2]; e2 = h2 + mid + e2[2:]
        for x, c in reversed(e2): s.R.push(x, c)
        s.toL()
    def popfront(s, q):
        """the first q elements of the chain (fewer if it is shorter)"""
        b = s.L.b; fr = []
        while q and b:
            x, c = b[0]
            if len(x) <= q:
                fr += x; q -= len(x)
                if c > 1: b[0] = (x, c-1)
                else: b.pop(0)
            else:
                fr += x[:q]
                b[:1] = [((e,), 1) for e in x[q:]] + ([(x, c-1)] if c > 1 else []); q = 0
        return fr
    @staticmethod
    def joins(e2, els):
        """the last two elements are unchanged, so the rest of the tape reads as before"""
        return len(els) > 1 and len(e2) > 1 and e2[-1] == els[-1] and els[-1][1] >= 1 and e2[-2] == els[-2]
    def small_window(s, pre):
        sv = list(s.R.b)
        els, wh = s.window(6)
        while True:
            try:
                m2, e2 = s.run(s.m, pre + els, wh)
                if wh or s.joins(e2, els): return m2, [((e,), 1) for e in e2]
            except Need: pass
            assert not wh
            if len(els) > 24: s.R.b = sv; raise Need()
            more, wh = s.window(max(4, len(els)))
            els += more
    def block_window(s, pre, CAP=5):
        s.nbw = getattr(s, 'nbw', 0) + 1
        R = s.R.b; nb = 4
        while True:
            nb = min(nb, len(R)); wh = nb == len(R)
            bl = R[len(R)-nb:][::-1]                      # tape order
            def go(caps):
                els = [e for (x, c), k in zip(bl, caps) for e in x*k]
                m2, e2 = s.run(s.m, pre + els, wh)
                if not wh and not s.joins(e2, els): raise Need()
                return m2, e2
            base = [min(c, CAP) for x, c in bl]
            try:
                m0, e0 = go(base)
                ins = []
                for i, (x, c) in enumerate(bl):
                    if c <= CAP: continue
                    c1 = list(base); c1[i] += 1; c2 = list(base); c2[i] += 2
                    m1, e1 = go(c1); mm, ee = go(c2)
                    assert m1 == m0 == mm
                    p1 = insertion(e1, e0); p2 = insertion(ee, e1)
                    assert p1 and p2 and p1[1] == p2[1] and p1[0] == p2[0] and len(p1[1]) == len(x), (p1, p2)
                    ins.append((p1[0], tuple(p1[1]), c - CAP))
                break
            except Need:
                assert not wh
                nb *= 2
        del R[len(R)-nb:]
        out = []; at = 0
        for q, W, n in sorted(ins, key=lambda z: z[0]):
            out += [((e,), 1) for e in e0[at:q]]; out.append((W, n)); at = q
        return m0, out + [((e,), 1) for e in e0[at:]]
    def setR_(s, e2):
        for e in reversed(e2): s.R.push((e,))
        s.toL()
    # -- fast operations
    def ispure(s):
        R = s.R.b
        return not R or (len(R) == 1 and R[0][0] == (('|', 1),))
    def fast_cross(s):
        R = s.R
        if len(R.b) < 2 or s.m < 6: return False
        e = R.b[-1]
        if e[0][0] != ('|', 1): return False
        # peek without disturbing
        if len(e[0]) != 1 or e[1] != 1: return False
        x, c = R.b[-2]
        if len(x) != 1 or c != 1 or x[0][0] not in ('1', '110'): return False
        mode = 'A' if x[0][0] == '1' else 'B'
        n = x[0][1] + (mode == 'A')
        if n < 1: return False
        sv = list(R.b)
        R.b.pop(); R.b.pop(); done = False
        while R:
            x, c = R.b[-1]
            if not (x[0][0] == '|' and x[0][1] >= 1): break
            if c >= 2 and n == x[-1][1] and all(w == '|' and k >= 1 for w, k in x):
                # period: cross x[-1], x[0], .., x[-2]
                per = [x[-1][1]] + [k for w, k in x[:-1]]; md = mode; outs = []; cost = 0; reps = 1
                for rep in (1, 2):
                    for k in per:
                        o, md, r = cross(md, k); outs.append(('|', o)); cost += r
                    if md == mode: break
                    reps = 2
                nx = R.b[-2][0][0][0] if len(R.b) > 1 else '|'
                q = min((c - (nx != '|' and x[-1][1] <= 1)) // reps, (s.m - 4)//cost)
                if q >= 1 and md == mode:
                    s.rounds += q*cost; s.m -= q*cost
                    s.steps += 4*cost*(q*(s.m + s.SL) + sum(o[1] for o in outs)*(q*(q-1)//2))
                    s.pushL(tuple(outs), q); s.ops += 1
                    R.b.pop()
                    if c - q*reps: R.b.append((x, c - q*reps))
                    done = True; continue
            o, md, r = cross(mode, n)
            if r > s.m - 4: break
            e = R.pop()
            if e[1] <= 1 and R and R.peek()[0] != '|':   # the canonical reading may shift: leave it to explicit rounds
                R.b.append(((e,), 1)); break
            s.add(r, s.m-r); s.m -= r; s.pushL((('|', o),)); s.ops += 1
            mode = md; n = e[1]; done = True
        if not done: R.b = sv; return False
        w, r = ('1', n-1) if mode == 'A' else ('110', n)
        if r == 0 and R and R.peek()[0] != '|':      # two words side by side are one word
            w2, r = R.pop(); w += w2
        R.b.append((((w, r),), 1)); R.b.append(((('|', 1),), 1))
        return True
    def walk(s):
        R = s.R.b
        if not R: return False
        x, c = R[-1]
        if c != 1 or len(x) != 1 or x[0][0] != '1': return False
        b = x[0][1]; j = (b-6)//2
        if s.L:
            j = min(j, (s.m-6)//2)
            if j < 1: return False
            w, a = s.L.pop(); s.SL -= a
            s.add(2*j, s.m-2*j); s.pushL(((w, a+6*j),)); s.m -= 2*j
        else:
            if j < 1 or s.m < 1: return False
            s.add(2*j); s.m += 4*j
        R[-1] = ((('1', b-2*j),), 1); s.ops += 1
        return True
    def step(s):
        if s.ispure():
            if not s.pure: s.npure += 1
            s.pure = True
            if s.m > 8 and s.R and s.R.b[0][1] > 12:
                m0, K0, L0 = s.m, s.R.b[0][1], list(s.L.b)
                s.explicit()
                assert s.m == m0-1 and s.R.b[0][1] == K0+1 and s.L.b == L0
                j = s.m - 3
                s.add(j, s.m-j); s.m -= j; s.R.b[0] = (s.R.b[0][0], K0+1+j); s.ops += 1
                return
        else: s.pure = False
        if s.fast_cross() or s.walk(): return
        s.explicit()
    def flat(s, lim=None):
        out = []
        for x, c in s.L.b: out += list(x)*c
        for x, c in reversed(s.R.b): out += list(x)*c
        return s.m, out
    def show(s):
        def f(x, c):
            t = ' '.join((w if w == '|' else '"%s"' % w) + ' ' + str(n) for w, n in x)
            return t if c == 1 else '[%s]x%d' % (t, c)
        return '%d %s' % (s.m, ' '.join([f(x, c) for x, c in s.L.b] + ['^'] + [f(x, c) for x, c in reversed(s.R.b)]))


def machine(m):
    e0, st = CORE[m]
    set_e0(e0)
    return Sim(start=st), st


def digits(n):
    return len(str(n)) - 1


def cmd_run(m, secs=60, every=1000):
    s, st = machine(m); t0 = time.time(); last = 0
    def line():
        print(f'{m} births {s.births}, regimes {s.npure}, operations {s.ops}, rounds 10^{digits(s.rounds)}, steps >= '
              f'10^{digits(s.steps)}, blocks {len(s.L.b) + len(s.R.b)}, round starts with 1111: {s.n1111}, words '
              f'before | (first at birth): { {w: b for w, (b, r) in s.words.items()} }', flush=True)
    try:
        while time.time() - t0 < secs:
            s.step()
            if s.births >= last + every: last = s.births; line()
        line(); print('no halt')
    except Halt:
        line(); print('HALT in round', s.rounds, s.show()[:2000])


def cmd_check(ms, rounds):
    for m in ms:
        s, st = machine(m); e = engine.Eng(); e.st = st; e.run_event(); r = 1; n = 0
        while s.rounds < rounds:
            while r < s.rounds: assert e.run_event(); r += 1
            if s.flat() != parse(e.R): print(m, 'MISMATCH in round', r); return 1
            assert s.steps <= e.steps
            n += 1; s.step()
        print(m, f'ok: the same tape after each of {n} operations, to round {r}, step {e.steps}')
    return 0


def cmd_check6(limit):
    from skip6 import Sim6
    from tok import show
    s, st = machine(THIS); e = engine.Eng(); e.st = st; e.run_event()
    z = Sim6(); z.compress(norm([([x[0]] if type(x) is list else x) for x in reversed(e.R)]))
    z.steps = e.steps; z.rounds = 1; seen = {}; was = True
    while z.steps < limit:
        z.step_any(); now = z.cursor_index() >= len(z.main) and not z.far
        if now and not was: seen[z.rounds] = (z.steps, show(z.main), z.K)
        was = now
    top = max(seen); n = 0
    while s.rounds <= top:
        if s.rounds in seen:
            steps, t, K = seen[s.rounds]; t = t.split(); m = 0; els = []; i = 0
            if t[0].isdigit(): m = int(t[0]); i = 1
            while i < len(t):
                w = t[i].strip('"'); k = 0; i += 1
                if i < len(t) and t[i].isdigit(): k = int(t[i]); i += 1
                els.append((w, k))
            if s.flat() != (m, els + [('|', 1)] * K) or s.steps > steps: print('MISMATCH in round', s.rounds); return 1
            n += 1; last = (s.rounds, steps)
        s.step()
    print(f'ok: the same tape at all {n} tapes without a cursor that both stop at; last: round {last[0]}, step {last[1]}')
    return 0


def cmd_regimes(n):
    s, st = machine(THIS); was = True; k = 0
    while k < n:
        now = s.ispure()
        if now and not was: k += 1; print(f'round {s.rounds}, birth {s.births}: {s.show()[:1000]}')
        was = now; s.step()


def cmd_shadow(n):
    runs = []
    for m in (THIS, '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---'):
        s, st = machine(m); d = {}
        while s.births < n:
            if s.m == 0 and s.L: d[s.births] = (s.L.b[0][0][0][1], s.rounds)
            s.step()
        runs.append(d)
    a, b = runs; k = [i for i in sorted(a) if i in b]
    bad = [i for i in k if a[i][0] != b[i][0]]
    print(f'births compared {len(k)}; the run eaten at birth first differs at birth {bad[0] if bad else None}'
          + (f', round {a[bad[0]][1]} and {b[bad[0]][1]}' if bad else ''))


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    a = sys.argv[1:]
    def pick(x): return list(CORE) if x == 'all' else [x]
    if a[0] == 'run': [cmd_run(m, *(int(float(x)) for x in a[2:])) for m in pick(a[1])]
    elif a[0] == 'check':
        rounds = [int(x) for x in a[1:] if x.isdigit()]; ms = [x for x in a[1:] if not x.isdigit()] or [THIS]
        sys.exit(cmd_check([m for x in ms for m in pick(x)], rounds[0] if rounds else 6000))
    elif a[0] == 'check6': sys.exit(cmd_check6(float(a[1]) if len(a) > 1 else 2e12))
    elif a[0] == 'regimes': cmd_regimes(int(a[1]) if len(a) > 1 else 12)
    elif a[0] == 'shadow': cmd_shadow(int(a[1]) if len(a) > 1 else 120)
