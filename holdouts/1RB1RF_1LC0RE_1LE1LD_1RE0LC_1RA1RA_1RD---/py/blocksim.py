#!/usr/bin/env python3
"""Exact block-list simulator for 1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---.

At the moments the head is in A on the first blank right of everything, the tape is a
list of blocks of 1s separated by single 0s that ends in a block of length 1.  One
"round" leads from such a moment to the next.  This program computes rounds on the
block list without stepping through the tape:

* A round is one "call" on the list.  A call on a list that ends in a digit block
  (length 2 mod 3) follows two rules (applyP):
    odd digit   [.., x, 6m+5]  ->  [.., x+6, 5^m]            (nothing passed left)
    even digit  [.., w, 6m+2]  ->  two calls on [.., w], then append 2, 5^m
  so an odd digit 6m+5 merges into its left neighbour in exactly 2^m calls and an even
  digit 6m+2 passes two calls to the left every 2^m calls.  N calls are done in bulk.
* Everything else (the head `6 2 6+3h`, blocks of length 0 mod 3, the returns that pop
  the stack of pending calls) is done by cell-by-cell simulation of a small window of
  the tape, memoised on the window's contents (G).  A window result is used only if the
  head never left the window, so it is exact for every tape that contains the window.

The pending calls sit on the tape right of the head as a stack of frames: the innermost
is `01p`, the others `10p`, each followed by `10` repeated (b-2)/2 times for a block of
length b; p says whether the frame's second call has started.

The two rules are proved in Lean for every block size (lean/Calls.lean: odd_call, even_call,
odd_merge, even_period).  The program itself is not verified; it is checked against direct simulation by
`check` (real rounds from blank tape), `selftest` (random lists) and `rules`
(the two rules against rule-free window simulation for blocks up to 209).

usage:
  blocksim.py check [STEPS]        compare with direct simulation from blank tape (default 2e7 steps)
  blocksim.py checkfile FILE       compare with rounds recorded by `tools/c/tmrun M N at A R K`
  blocksim.py selftest [SECONDS]   random block lists against direct simulation
  blocksim.py rules                the two call rules for blocks up to 209
  blocksim.py run SECONDS [TSV]    run rounds from blank tape, log every head collapse
  blocksim.py halts                which bare heads `6 2 6+3h 2^k` halt
  blocksim.py nested K [SECONDS]   keep K blocks of the frozen left part, random list after them: bare-head calls, halts
  blocksim.py capacity [SECONDS]   calls each frozen prefix takes before the head is called again
  blocksim.py collapse             does the frozen stack prefix protect the collapse?
"""
import sys, time, random
sys.setrecursionlimit(1000000)
MACHINE = '1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---'
T = {}
for _i, _s in enumerate(MACHINE.split('_')):
    for _y in range(2):
        _t = _s[3*_y:3*_y+3]
        T[(_i, _y)] = None if _t[2] == '-' else (int(_t[0]), 1 if _t[1] == 'R' else -1, ord(_t[2]) - 65)
A, B, C, D, E, F = range(6)
# a configuration is (mode, L, Rs): block list L, then the cells Rs starting with the
# separator 0; the head is on Rs[offset] in the given state.
MODE = {'call': (0, C), 'ret': (1, E), 'start': (2, A)}
FIRST = [9, 2, 2]          # the round tape `9 2 2 1` at step 124 from blank tape


class Halt(Exception):
    pass


class Budget(Exception):
    pass


class Abn(Exception):
    """a call the rules do not cover: w0 is the list it is made on, frames the stack above it"""
    def __init__(self, w0, done):
        self.w0 = w0
        self.done = done
        self.frames = []


def enc(blocks):
    out = []
    for b in blocks:
        out += [1]*b + [0]
    return out[:-1] if out else []


def parse(cells, whole):
    """cells -> block list, or None if they are not blocks separated by single 0s"""
    if whole:
        i = 0
        while i < len(cells) and cells[i] == 0:
            i += 1
        cells = cells[i:]
    if not cells or cells[0] != 1 or cells[-1] != 1:
        return None
    out = []
    run = 0
    for c in cells:
        if c:
            run += 1
        else:
            if run == 0:
                return None
            out.append(run)
            run = 0
    out.append(run)
    return out


STAT = dict(sims=0, simsteps=0, abn=0, G=0)
MEMO = {}
BUDGET = 3*10**6      # cell steps in one window simulation
GLIMIT = 10**8        # window lookups in one round
WATCH = ()            # depths K: applyP notes in ARRIVED how many calls first reach the list cut to K blocks
ARRIVED = {}
HLOG = []             # (third block of the head, cells right of it) at each bare-head call


def simulate(mode, suf, Lw, Rp, Rw):
    """run the window (last blocks `suf` of the list, first cells `Rp` of the right side)
    to the next event.  Lw/Rw: the window holds the whole list / the whole right side.
    returns 'L' or 'R' (the head left the window on that side), ('halt', n), or
    (kind, blocks, cells) with kind call | ret | end."""
    STAT['sims'] += 1
    lo = 64 if Lw else 1
    cells = [0]*lo + enc(list(suf)) + list(Rp)
    sep = len(cells) - len(Rp)
    off, q = MODE[mode]
    h = sep + off
    n = 0
    if h >= len(cells):
        cells.append(0)
    while n < BUDGET:
        tr = T[(q, cells[h])]
        if tr is None:
            STAT['simsteps'] += n
            return ('halt', n)
        cells[h] = tr[0]
        ph = h
        h += tr[1]
        q = tr[2]
        n += 1
        if h < lo:
            if not Lw:
                STAT['simsteps'] += n
                return 'L'
            if h < 2:
                cells = [0]*64 + cells
                h += 64
                ph += 64
                lo += 64
        elif h >= len(cells):
            if not Rw:
                STAT['simsteps'] += n
                return 'R'
            cells.append(0)
        if cells[h] == 0:
            if q == C and h < ph and cells[h-1] == 1:
                # C arrives from the right on a separator: the start of a call
                if h+2 >= len(cells):
                    if not Rw:
                        STAT['simsteps'] += n
                        return 'R'
                elif cells[h+1] == 0 and cells[h+2] == 1:
                    b = parse(cells[(0 if Lw else lo):h], Lw)
                    if b is not None:
                        R = cells[h:]
                        if Rw:
                            while len(R) > 4 and R[-1] == 0:
                                R.pop()
                        STAT['simsteps'] += n
                        return ('call', b, R)
            elif q == A and Rw and cells[h-1] == 1 and cells[h-2] == 0 and not any(cells[h:]):
                # A on the first blank right of everything, after a block of length 1
                b = parse(cells[(0 if Lw else lo):h], Lw)
                if b is not None:
                    STAT['simsteps'] += n
                    return ('end', b, [])
        if q == E and h > ph and cells[ph] == 0 and cells[ph-1] == 1:
            # E leaves a separator to the right (the end of a call is one of these moments)
            b = parse(cells[(0 if Lw else lo):ph], Lw)
            if b is not None:
                R = cells[ph:]
                if Rw:
                    while len(R) > 2 and R[-1] == 0:
                        R.pop()
                STAT['simsteps'] += n
                return ('ret', b, R)
    raise Budget('cell steps')


def step(mode, L, Q, rfix=False, part=False):
    """advance the configuration (mode, L, Rs) to its next event by window simulation; returns the event's kind.
    Q is Rs with its first cell at the end.  L and Q are changed in place, at their ends only.
    With rfix the right window is all of Rs and may not grow (returns None if it must); with part the first
    entry of L only says that there is more, and the window may not reach it (None again)."""
    STAT['G'] += 1
    j = 1
    r = 4
    while True:
        j = min(j, len(L))
        Lw = (j == len(L))
        if Lw and part:
            return None
        r = min(r, len(Q))
        Rw = (r == len(Q)) and not rfix
        key = (mode, tuple(L[-j:]), Lw, tuple(Q[:-r-1:-1]), Rw)
        res = MEMO.get(key)
        if res is None:
            res = simulate(*key)
            MEMO[key] = res
        if res == 'L':
            j += 1
            continue
        if res == 'R':
            if rfix:
                return None
            r += 3
            continue
        if res[0] == 'halt':
            raise Halt(res[1])
        kind, nb, nR = res
        L[-j:] = nb
        Q[-r:] = nR[::-1]
        return kind


def local_call(L, p):
    """one call on L (in place) under a frame in phase p; False, and L as before, unless it ends normally having read
    nothing right of that frame's three cells"""
    want = [p, 0, 0, 0]
    n = max(0, len(L)-40)
    Q = [p, 1, 0, 0]
    mode = 'call'
    W = L[n:]
    if n:
        W = [0] + W
    try:
        for _ in range(40):
            mode = step(mode, W, Q, True, n > 0)
            if mode != 'ret':
                return False
            if Q == want:
                L[n:] = W[1:] if n else W
                return True
    except (Halt, Budget):
        return False
    return False


def rest(m, r):
    """what a digit block 6m+2 looks like after r calls, 0 <= r < 2^m, once its two calls to the left are done:
    r-1 calls on [2, 5^m], which never reach the 2"""
    if r == 0:
        return [6*m+2]
    X = [2] + [5]*m
    n = r-1
    while n:
        a = (X[-1]-5)//6
        if n >= 1 << a:
            X[-2:] = [X[-2]+6*a+6]
            n -= 1 << a
        else:
            X[-2:] = [X[-2]+6] + [5]*a
            n -= 1
    return X


def applyP(L, N, p0):
    """N calls in a row on L, the first under phase p0; raises Abn at a call the rules do not cover.
    N calls on [w, 6m+2] are 2*ceil(N/2^m) calls on w, and then the block is as after N mod 2^m calls, so
    the list is gone through once from right to left.  L is changed in place.  The stack holds (kind, m, count, calls wanted, phase)."""
    done = 0
    stack = []
    while True:
        if N == 0:
            for kind, m, cnt, N0, p0 in reversed(stack):
                L.extend([2]*cnt if kind == 0 else rest(m, N0 & ((1 << m)-1)))
            return L
        d = L[-1]
        n = len(L)
        for k in WATCH:
            if n <= k and k not in ARRIVED:
                ARRIVED[k] = N
        if d % 6 == 5 and n >= 2 and L[-2] % 3 == 2:             # odd digit after a digit
            m = (d-5)//6
            t = 1 << m
            if N >= t:                                          # 2^m calls merge it into its neighbour
                L[-2:] = [L[-2]+d+1]
                N -= t
                done += t
            else:
                L[-2:] = [L[-2]+6] + [5]*m
                N -= 1
                done += 1
        elif d % 6 == 2 and n >= 2:
            t = 0
            while d == 2 and t < n-1 and L[-1-t] == 2:           # t zero digits: N*2^t calls pass through
                t += 1
            if t:
                del L[-t:]
                stack.append((0, 0, t, N, done))
                N <<= t
            else:                                               # even digit 6m+2
                m = (d-2)//6
                L.pop()
                stack.append((1, m, 1, N, done))
                N = 2*((N + (1 << m) - 1) >> m)
            done = 0
            p0 = 0
        else:
            if not local_call(L, (p0+done) % 2):
                e = Abn(L, done)
                ed = done
                for kind, m, cnt, N0, done0 in reversed(stack):
                    if kind == 0:
                        for i in range(cnt):
                            e.frames.append((0, (ed >> i) & 1))
                        ed = done0 + (ed >> cnt)
                    else:
                        e.frames.append((m, ed % 2))
                        ed = done0 + ((ed//2) << m)
                e.done = ed
                raise e
            N -= 1
            done += 1


def frame_cells(frames):
    """frames, innermost first, as (m, phase) of digit blocks 6m+2 -> cells"""
    out = []
    for i, (m, p) in enumerate(frames):
        out += ([0, 1, p] if i == 0 else [1, 0, p]) + [1, 0]*(3*m)
    return out


def parse_frames(Rs):
    """Rs = separator + frames -> [(pairs of `10`, phase), ...] innermost first, and the cells left over"""
    s = Rs[1:]
    out = []
    i = 0
    if s[0:2] != [0, 1]:
        return out, s
    while True:
        if i+2 >= len(s):
            return out, s[i:]
        p = s[i+2]
        i += 3
        j = 0
        while s[i:i+2] == [1, 0] and s[i+2:i+4] == [1, 0]:
            j += 1
            i += 2
        out.append((j, p))
        if s[i:i+2] != [1, 0]:
            return out, s[i:]


def run_cfg(mode, L, Rs, rules=True):
    """run a configuration to the end of its round; returns the next round's list (without the final 1)"""
    L = list(L)
    Q = list(Rs)[::-1]
    g0 = STAT['G']
    while True:
        if STAT['G'] - g0 > GLIMIT:
            raise Budget('window lookups')
        if mode == 'call' and rules:
            try:
                L = applyP(L, 1, Q[-4])
                mode = 'ret'
                Q[-3] = 0
                continue
            except Abn as e:
                STAT['abn'] += 1
                if e.frames:
                    Q[-3:] = ([0] + frame_cells(e.frames) + [1, 0])[::-1]
                L = e.w0
                if len(L) == 3:
                    HLOG.append((L[2], Q[::-1]))
        mode = step(mode, L, Q)
        if mode == 'end':
            return L[:-1]


def round_(L, rules=True):
    """one round: tape L + [1] with the head in A on the blank right of it -> the next such list"""
    return run_cfg('start', L, [0, 1, 0], rules)


def direct(L, budget=10**7):
    """the same round by plain simulation"""
    cells = [0]*200 + enc(L+[1]) + [0]
    h = len(cells)-1
    q = A
    n = 0
    while n < budget:
        tr = T[(q, cells[h])]
        if tr is None:
            return 'HALT'
        cells[h] = tr[0]
        h += tr[1]
        q = tr[2]
        n += 1
        if h >= len(cells):
            cells.append(0)
        if h < 2:
            cells = [0]*200 + cells
            h += 200
        if q == A and cells[h] == 0 and cells[h-1] == 1 and cells[h-2] == 0 and h >= len(cells)-2 and not any(cells[h:]):
            b = parse(cells[:h], True)
            if b is not None:
                return b[:-1]
    return 'BUDGET'


def blank_rounds(steps):
    """round tapes of the run from blank tape, by plain simulation: [(step, list without final 1)]"""
    cells = [0]*4096
    h = 2048
    q = A
    hi = h
    out = []
    for n in range(1, steps+1):
        tr = T[(q, cells[h])]
        if tr is None:
            raise Halt(n)
        cells[h] = tr[0]
        h += tr[1]
        q = tr[2]
        if h > hi:
            hi = h
            if h >= len(cells)-2:
                cells += [0]*4096
            if q == A and cells[h-1] == 1 and cells[h-2] == 0:
                b = parse(cells[:h], True)
                if b is not None:
                    out.append((n, b[:-1]))
        elif h == hi and q == A and cells[h] == 0 and cells[h-1] == 1 and cells[h-2] == 0:
            b = parse(cells[:h], True)
            if b is not None:
                out.append((n, b[:-1]))
        if h < 2:
            cells = [0]*4096 + cells
            h += 4096
            hi += 4096
    return out


def compare(rows):
    bad = 0
    n = 0
    start = [i for i, (s, L) in enumerate(rows) if L == FIRST][0]
    for i in range(start, len(rows)-1):
        try:
            got = round_(rows[i][1])
        except Halt:
            got = 'HALT'
        n += 1
        if got != rows[i+1][1]:
            bad += 1
            print('MISMATCH after step', rows[i][0], '\n  got ', got, '\n  real', rows[i+1][1])
    print('%d rounds compared (steps %d to %d), %d mismatches; %d cell steps simulated in windows'
          % (n, rows[start][0], rows[-1][0], bad, STAT['simsteps']))
    return bad


def cmd_check(steps):
    return compare(blank_rounds(steps))


def cmd_checkfile(path):
    rows = []
    for l in open(path):
        p = l.split()
        if len(p) < 3 or not p[0].isdigit() or p[-1] != 'A>0':
            continue
        b = []
        ok = True
        for t in p[1:-1]:
            if t.startswith('1'):
                b.append(int(t.split('^')[1]) if '^' in t else 1)
            elif t != '0':
                ok = False
        if ok and b and b[-1] == 1:
            rows.append((int(p[0]), b[:-1]))
    return compare(rows)


def cmd_selftest(seconds):
    random.seed(1)
    global GLIMIT
    GLIMIT = 200000
    bad = n = halts = skipped = 0
    t0 = time.time()
    while time.time()-t0 < seconds:
        h = random.choice([0, 0, 0, 1, 2, 3, 4, 6, 8])
        L = [6, 2, 6+3*h]
        for _ in range(random.randint(0, 7)):
            L.append(random.choice([2, 2, 5, 5, 5, 8, 11, 11, 14, 17, 23, 6, 9, 12, 15]))
        L += [2]*random.randint(0, 7)
        d = direct(L, budget=3*10**5)
        if d == 'BUDGET':
            skipped += 1
            continue
        try:
            r = round_(L)
        except Halt:
            r = 'HALT'
        except Budget:
            r = 'BUDGET'
        n += 1
        halts += (d == 'HALT')
        if r != d:
            bad += 1
            print('MISMATCH', L, '\n  direct', d, '\n  fast  ', r)
    print('%d random lists, %d mismatches, %d of them halt; %d skipped (no round end in 3e5 direct steps)'
          % (n, bad, halts, skipped))
    return bad


def cmd_rules():
    global GLIMIT
    GLIMIT = 20000
    n = bad = 0
    for d in range(2, 210, 3):
        for x in (5, 8, 128):
            for tail in (0, 2):
                for pre in ([6, 2, 6, 5], [6, 2, 12, 5, 2]):
                    L = pre + [x, d] + [2]*tail
                    res = []
                    for rules in (True, False):
                        try:
                            res.append(round_(L, rules))
                        except Halt:
                            res.append('HALT')
                        except Budget:
                            res.append('BUDGET')
                    n += 1
                    if res[0] != res[1]:
                        bad += 1
                        print('MISMATCH', L, res)
    print('%d lists with blocks up to 209: %d mismatches between rules and rule-free window simulation' % (n, bad))
    return bad


def cmd_run(seconds, tsv):
    L = list(FIRST)
    i = 0
    t0 = time.time()
    pb = pa = None
    best = 0        # largest k of a round done purely by the rules: it takes more than 2^k steps

    def cp(a, b):
        n = 0
        while n < min(len(a), len(b)) and a[n] == b[n]:
            n += 1
        return n
    out = open(tsv, 'w') if tsv else sys.stdout
    out.write('round\tblocks\ttail\tlog2_steps_lower\thead_max\tframes\tcommon_before\tcommon_after\n')
    collapses = 0
    while time.time()-t0 < seconds:
        del HLOG[:]
        a = STAT['abn']
        k = 0
        while k < len(L) and L[-1-k] == 2:
            k += 1
        try:
            L2 = round_(L)
        except Halt:
            out.write('HALT in round %d\n' % i)
            print('HALT in round', i, L)
            return 1
        if STAT['abn'] == a:
            best = max(best, k)
        if HLOG:
            collapses += 1
            hm = max(b for b, _ in HLOG)
            fr = len(parse_frames(HLOG[-1][1])[0])
            out.write('%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n' % (i, len(L), k, best, hm, fr, cp(L, pb) if pb else 0, cp(L2, pa) if pa else 0))
            out.flush()
            pb, pa = L, L2
        L = L2
        i += 1
    print('%d rounds after step 124, %d rounds with a bare head, no halt; more than 2^%d steps; list of %d blocks'
          % (i, collapses, best, len(L)), file=sys.stderr)
    return 0


def cmd_halts():
    global GLIMIT
    GLIMIT = 20000
    print('bare head 6 2 6+3h followed by k blocks of 2 (and the final 1):  . round ends   H halt   ? no end found')
    print(' h  k=0..24')
    for h in range(0, 25):
        row = ''
        for k in range(0, 25):
            try:
                round_([6, 2, 6+3*h] + [2]*k)
                row += '.'
            except Halt:
                row += 'H'
            except Budget:
                row += '?'
        print('%2d  %s' % (h, row), flush=True)
    return 0


# the innermost frames of the stack at every head collapse from round 222 on, as (pairs of `10`, phase)
FROZEN = [(3, 1), (63, 0), (3, 1), (3, 0), (6, 0), (3, 1), (0, 0), (3, 0), (6, 1), (3, 1), (0, 0),
          (9, 0), (9, 1), (6, 1), (6, 1), (3, 1), (0, 0), (9, 0), (9, 1), (3, 1), (6, 0), (3, 1)]


def cmd_collapse():
    global GLIMIT
    GLIMIT = 300000
    random.seed(5)

    def cells(fr):
        out = [0]
        for i, (j, p) in enumerate(fr):
            out += ([0, 1, p] if i == 0 else [1, 0, p]) + [1, 0]*j
        return out
    print('call on the bare head 6 2 30 under the first c frozen frames, then random digit frames: halts in 300 trials')
    for c in range(0, 23):
        halts = n = noend = 0
        for _ in range(300):
            fr = FROZEN[:c] + [(3*random.choice([0, 0, 0, 1, 1, 2, 3]), random.randint(0, 1))
                               for _ in range(random.randint(2, 40))] + [(0, 1)]
            try:
                run_cfg('call', [6, 2, 30], cells(fr))
                n += 1
            except Halt:
                halts += 1
                n += 1
            except Budget:
                noend += 1
        print('c=%2d  halts %3d of %d   (no round end found: %d)' % (c, halts, n, noend), flush=True)
    return 0


def frozen_list(rounds):
    """the list right after the last collapse in the first `rounds` rounds"""
    L = list(FIRST)
    after = None
    for _ in range(rounds):
        del HLOG[:]
        L = round_(L)
        if HLOG:
            after = L
    return after


def cmd_nested(K, seconds):
    """rounds with a collapse, from lists made of K frozen blocks, 8 random digit blocks and 6 to 30 blocks of 2"""
    global GLIMIT
    after = frozen_list(450)
    GLIMIT = 60000
    random.seed(77+K)
    cnt = {1: [0, 0], 2: [0, 0]}
    t0 = time.time()
    while time.time()-t0 < seconds:
        L = after[:K] + [random.choice([2, 5, 8, 11, 14, 17]) for _ in range(8)] + [2]*random.randint(6, 30)
        for _ in range(80):
            del HLOG[:]
            h = 0
            try:
                L = round_(L)
            except Halt:
                h = 1
            if HLOG or h:
                c = cnt[min(max(len(HLOG), 1), 2)]
                c[0] += 1
                c[1] += h
                break
    print('K=%d: rounds with one bare-head call %d, halts %d; with two or more %d, halts %d'
          % (K, *cnt[1], *cnt[2]))
    return 0


def cmd_capacity(seconds):
    """log2 of the number of calls in a row the first k blocks take before a call the rules do not cover (at the head)"""
    import math
    L = list(FIRST)
    t0 = time.time()
    i = 0
    ks = (28, 40, 60, 100, 200)
    print('round  blocks  bare-head calls  ' + '  '.join('k=%d' % k for k in ks))
    while time.time()-t0 < seconds:
        del HLOG[:]
        L = round_(L)
        i += 1
        if HLOG:
            row = []
            for k in ks:
                if k > len(L):
                    continue
                try:
                    applyP(L[:k], 1 << 4000, 0)
                except Abn as e:
                    row.append('%.1f' % math.log2(e.done) if e.done else '-')
            print('%5d  %6d  %d  %s' % (i-1, len(L), len(HLOG), '  '.join(row)), flush=True)
    return 0


if __name__ == '__main__':
    a = sys.argv[1:]
    if not a:
        print(__doc__)
        sys.exit(0)
    if a[0] == 'check':
        sys.exit(1 if cmd_check(int(float(a[1])) if len(a) > 1 else 2*10**7) else 0)
    if a[0] == 'checkfile':
        sys.exit(1 if cmd_checkfile(a[1]) else 0)
    if a[0] == 'selftest':
        sys.exit(1 if cmd_selftest(float(a[1]) if len(a) > 1 else 60) else 0)
    if a[0] == 'rules':
        sys.exit(1 if cmd_rules() else 0)
    if a[0] == 'run':
        sys.exit(cmd_run(float(a[1]), a[2] if len(a) > 2 else None))
    if a[0] == 'halts':
        sys.exit(cmd_halts())
    if a[0] == 'collapse':
        sys.exit(cmd_collapse())
    if a[0] == 'nested':
        sys.exit(cmd_nested(int(a[1]), float(a[2]) if len(a) > 2 else 45))
    if a[0] == 'capacity':
        sys.exit(cmd_capacity(float(a[1]) if len(a) > 1 else 40))
    print(__doc__)
    sys.exit(2)
