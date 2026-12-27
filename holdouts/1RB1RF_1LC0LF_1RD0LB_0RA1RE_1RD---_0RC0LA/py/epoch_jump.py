#!/usr/bin/env python3
"""The token pass `spass` (lean/Scan.lean) in jumps: whole epochs in seconds, exact (27 December 2026).

A frame is a group list and the old tape. Whenever the groups next to the head are counter tokens and the old tape is
a run of old W's, blank, or 0101, many passes are done at once: each digit takes the carries that reach it in closed
form (state + count mod 4, one W written per a-pass, one W eaten per b-stop), and the jump ends just before a carry
leaves the tokens or a b meets the wall below it. All other passes are done one at a time as in lean/Scan.lean.
Besides a b c d f, W, w this treats P = 3.3 / S = 2.4 (a wall that lets every other carry through) and F = 3.6 (a b
fused with one).

    python3 epoch_jump.py run A|E N [-words]   # the first N overflows from blank tape, with the group list
    python3 epoch_jump.py check                # against xpass_fast (known overflows and random frames), about 15 s
    python3 epoch_jump.py clusters A|E N       # wall clusters (gaps below 4 W) at each overflow and how deep they go
"""
import collections, os, random, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
TOK = {(2, 2): 'W', (2, 3): 'w', (2, 5): 'a', (2, 1): 'b', (3, 4): 'c', (4, 3): 'd', (3, 5): 'f', (3, 7): 'ca',
       (3, 3): 'P', (2, 4): 'S', (3, 6): 'F'}
GRP = {v: k for k, v in TOK.items()}
IX = 'abcd'


# ---- one pass, on run-length group lists [(p, q, n)], nearest first (lean/Pass.lean, lean/Scan.lean) ---------------
def isPass(p, q): return p >= 1 and q >= 2 and q % 3 != 1
def Rs(p, q): return [(2, 1, q // 3 - 1), (2, p + 1, 1)] if q % 3 == 0 else [(2, 1, q // 3), (2, p, 1)]
def MRs(p, q, P): return [(2, 1, q // 3 - 1), (P, p + 3, 1)] if q % 3 == 0 else [(2, 1, q // 3), (P, p + 2, 1)]


def push(L, g):
    p, q, n = g
    if n <= 0:
        return
    if L and L[-1][0] == p and L[-1][1] == q:
        L[-1] = (p, q, L[-1][2] + n)
    else:
        L.append((p, q, n))


def cat(*ls):
    out = []
    for l in ls:
        for g in l:
            push(out, g)
    return out


def expand(pre):
    out = []
    for p, q, n in pre:
        rs = Rs(p, q)
        if rs[0][2] == 0:
            push(out, (rs[1][0], rs[1][1], n))
        else:
            for _ in range(n):
                for g in rs:
                    push(out, g)
    return out


def split(gs):
    i = 0
    while i < len(gs) and isPass(gs[i][0], gs[i][1]):
        i += 1
    return gs[:i], gs[i:]


def turn(rest):
    if not rest:
        return 'E', 1, []
    p, q, n = rest[0]
    tail = ([(p, q, n - 1)] if n > 1 else []) + rest[1:]
    if p >= 2 and q == 1:
        return 'E', p + 1, tail
    if p >= 2 and q >= 4 and q % 3 == 1:
        return 'C', cat([(2, 1, (q - 4) // 3), (p + 1, 3, 1)], tail)
    return None


def core(gs):
    pre, rest = split(gs); t = turn(rest)
    if t is None:
        return None
    if t[0] == 'C':
        return cat(expand(pre), t[1])
    if not pre:
        return None
    p, q, n = pre[-1]
    return cat(expand(pre[:-1] + ([(p, q, n - 1)] if n > 1 else [])), MRs(p, q, t[1]), t[2])


def cvw(p, q):
    z = [0, 1, 0, 0, 1, 0] * (q // 3)
    return [0, 1] * p + z if q % 3 == 0 else [0, 1] * p + [0] + z + [0, 1, 0]


class Old:
    """The old tape: the cells `pre`, then the old groups `runs` (the next one last), unpacked when read. A group
    ('raw', cells, 1) holds left-over cells of the tape before that."""
    def __init__(s, pre, runs):
        s.pre, s.runs = list(pre), runs

    def cell(s, i):
        while len(s.pre) <= i and s.runs:
            p, q, n = s.runs.pop()
            if n > 1:
                s.runs.append((p, q, n - 1))
            s.pre += list(q) if p == 'raw' else cvw(p, q)
        return s.pre[i] if i < len(s.pre) else 0

    def blank_from(s, i): return not s.runs and not any(s.pre[i:])

    def drop(s, i, new):
        s.cell(i); return Old(new + s.pre[i:], s.runs)


def scan(p, q, y, i):
    acc = []
    while True:
        t = [y.cell(i + k) for k in range(4)]
        if t[:2] == [1, 0]:
            q += 1; i += 2
        elif t == [0, 1, 0, 0]:
            if q == 0:
                p += 2
            else:
                acc = [(p, q, 1)] + acc; p, q = 2, 0
            i += 4
        elif t == [0, 0, 1, 0]:
            if q == 0:
                p += 2
            elif q == 1:
                p += 3; q = 0
            else:
                acc = [(p, q - 1, 1)] + acc; p, q = 3, 0
            i += 4
        elif t == [0, 1, 0, 1]:
            return (acc, y.drop(i + 4, [0, 1] * p + [0])) if q == 0 else ([(p, q, 1)] + acc, y.drop(i + 4, [0]))
        elif y.blank_from(i):
            return (acc, Old([0, 1] * p, [])) if q == 0 else ([(p, q, 1)] + acc, Old([], []))
        else:
            return None


def spass(gs, y):
    c = core(gs)
    if y.cell(0) != 0:
        return None
    if c is not None:
        r = scan(2, 0, y, 1)
        return None if r is None else (cat(r[0], c), r[1])
    pre, rest = split(gs); t = turn(rest)
    if not pre and t is not None and t[0] == 'E':
        r = scan(t[1], 2, y, 1)
        return None if r is None else (cat(r[0], t[2]), r[1])
    return None


# ---- many passes at once ------------------------------------------------------------------------------------------
def hits(s, n, x):
    """How many of n arrivals at a digit in state s find it in state x."""
    o = (IX.index(x) - IX.index(s)) % 4
    return 0 if n <= o else (n - o - 1) // 4 + 1


def inv(s, r):
    """Arrivals a digit in state s needs to pass on r carries (`inv` in lean/Clock.lean)."""
    if r <= 0:
        return 0
    o = r % 2
    return {'a': 2 * r - o, 'd': 2 * r - 1 if o else 2 * r - 2, 'c': 2 * r if o else 2 * r - 1,
            'b': 2 * r + 1 if o else 2 * r}[s]


def parse(gs):
    """[token, W's between it and the token before it], nearest first; then the W's after the last one, and the rest.
    A ca is an a and a c at gap -1."""
    el = []; r = 0
    for i, (p, q, n) in enumerate(gs):
        k = TOK.get((p, q))
        if k is None:
            return el, r, gs[i:]
        if k == 'W':
            r += n; continue
        for _ in range(n):
            if k == 'ca':
                el += [('a', r), ('c', -1)]
            else:
                el.append((k, r))
            r = 0
    return el, r, []


def jump_length(el):
    """The most carries that can enter with no carry leaving the tokens, no b meeting a wall, no fused digit reached."""
    L = 0
    for i in range(len(el) - 1, -1, -1):
        s, r = el[i]
        if s == 'w':
            continue
        if s in 'PS':
            L = 2 * L + (s == 'S')
        elif s in 'fF':
            L = 0
        else:
            L = inv(s, L + 1) - 1
            if i > 0 and el[i - 1][0] in 'wPS':
                L = min(L, (1 - IX.index(s)) % 4 + 4 * r)
    return L


def jump(el, last, n, add):
    """n carries enter and `add` W's are written in front."""
    out = []
    for s, r in el:
        if s == 'w' or (s in 'fF' and n == 0):
            out.append((s, r + add)); add = 0
        elif s in 'PS':
            out.append((s if n % 2 == 0 else 'PS'[s == 'P'], r + add)); add = 0
            n = (n + (s == 'P')) // 2
        else:
            out.append((IX[(IX.index(s) + n) % 4], r + add - hits(s, n, 'b')))
            add = hits(s, n, 'a'); n = add + hits(s, n, 'd')
    assert n == 0
    L = []
    for s, r in out:
        if r == -1:
            assert s == 'c' and L[-1][:2] == GRP['a']
            p, q, m = L.pop(); push(L, (p, q, m - 1)); push(L, GRP['ca'] + (1,)); continue
        assert r >= 0
        push(L, (2, 2, r)); push(L, GRP[s] + (1,))
    push(L, (2, 2, last + add))
    return L


STEADY = [0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0]     # `y7` of lean/Clock.lean and the end of an old W
Y01 = [0, 1, 0, 1]
RES = [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0]        # what an overflow leaves in front of the old groups


def step(gs, y):
    """(groups, old tape, passes done), or None when the pass is not defined (an overflow, on every run so far)."""
    mode = None
    if y.runs:
        if y.pre == STEADY and y.runs[-1][:2] == (2, 2):
            mode, cap = 'read', y.runs[-1][2]
    elif y.pre == Y01 or not any(y.pre):
        mode, cap = 'end', None
    if mode:
        el, last, rest = parse(gs); full = y.pre == Y01
        if el and not (mode == 'end' and not full and el[0] == ('b', 0)):
            k = jump_length(el)
            if cap is not None:
                k = min(k, cap)
            if k:
                g = jump(el, last, k, k if mode == 'read' else (k + full) // 2)
                for t in rest:
                    push(g, t)
                if mode == 'end':
                    return g, Old(Y01 if full == (k % 2 == 0) else [], []), k
                p, q, n = y.runs.pop(); push(y.runs, (p, q, n - k))
                return g, y, k
    r = spass(gs, y)
    return None if r is None else (r[0], r[1], 1)


def epoch(gs, y, trace=None):
    """Passes until the next overflow, and the frame there."""
    t = 0
    while True:
        if trace:
            trace(t, gs, y)
        r = step(gs, y)
        if r is None:
            return t, gs, y
        gs, y, k = r; t += k


def used_up(y): return not y.runs and (y.pre == Y01 or not any(y.pre))


def after_overflow(gs, y):
    """The frame two passes after an overflow: no groups, and the old groups on the old tape, farthest first."""
    assert gs[-1] == (1, 4, 1) and all(isPass(p, q) for p, q, _ in gs[:-1]), 'not an overflow: %s' % gs[-3:]
    left = [('raw', tuple(y.pre), 1)] if any(y.pre) else []
    return [], Old(RES, y.runs + left + gs[:-1])


START = {'A': (113, '1.4 2.6 3.5 3.6 W2 2.5 W3 4.3 W6 4.3 W13 2.5 W28'),
         'E': (35, '1.4 2.5 2.3 4.3 2.5 2.3 2.5 W1 4.3 W4')}    # first overflow with groups (xpass_fast)


def word(s):
    """Farthest first text to groups, nearest first."""
    out = []
    for t in s.split():
        push(out, (2, 2, int(t[1:])) if t[0] == 'W' else tuple(map(int, t.split('.'))) + (1,))
    return out[::-1]


def show(gs):
    """Farthest first."""
    return ' '.join('W%d' % n if (p, q) == (2, 2) else TOK.get((p, q), '%d.%d' % (p, q)) + ('^%d' % n if n > 1 else '')
                    for p, q, n in reversed(gs))


def overflows(S, n):
    """(pass, groups, old tape used up) for the n overflows after the first one."""
    t, w = START[S]; gs, y = word(w), Old([], [])
    for _ in range(n):
        gs, y = after_overflow(gs, y)
        k, gs, y = epoch(gs, y); t += 2 + k
        yield t, gs, used_up(y)


def num(t): return str(t) if t < 10 ** 12 else '2^%.1f' % ((t.bit_length() - 53) + __import__('math').log2(t >> (t.bit_length() - 53)))


def clusters(gs):
    """Tokens closer than 4 W's, farthest first: (index of the first token, tokens and gaps)."""
    out = []; gap = 4; i = 0
    for p, q, n in reversed(gs):
        if (p, q) == (2, 2):
            gap = n; continue
        for _ in range(n):
            t = TOK.get((p, q), '%d.%d' % (p, q))
            if gap >= 4 or not out:
                out.append((i, [t]))
            else:
                out[-1][1].extend(['W%d' % gap, t] if gap else [t])
            gap = 0; i += 1
    return i, out


# ---- checks -------------------------------------------------------------------------------------------------------
def fast():
    exe = '/tmp/xpass_fast_ej'
    subprocess.run(['g++', '-O2', '-o', exe, os.path.join(HERE, 'xpass_fast.cpp')], check=True, capture_output=True)
    return exe


def check():
    exe = fast(); ok = True
    for S, n, last in (('E', 2, 13988797), ('A', 2, 94887320)):
        t = [x for x in overflows(S, n)][-1]
        out = subprocess.run([exe, S, str(last + 1), '-tok', '-at', str(last)], capture_output=True, text=True).stdout
        v = list(map(int, [l for l in out.splitlines() if l.startswith('AT')][0].split('|')[0].split()[3:]))
        real = [tuple(v[i:i + 3]) for i in range(0, len(v), 3)][::-1]
        good = t[0] == last and t[1] == real; ok &= good
        print('start %s: overflow at pass %d, group list %s' % (S, t[0], 'equal to xpass_fast' if good else 'DIFFERS'))
    random.seed(20261227); lines = []; mine = []
    for _ in range(1500):
        far = [(1, 4, 1)]
        for _ in range(random.randint(2, 12)):
            push(far, (2, 2, random.randint(0, 9)))
            push(far, GRP[random.choice('aabbccddwwwfPSF')] + (1,))
        push(far, (2, 2, random.randint(1, 5))); y = random.choice([[], Y01])
        lines.append('%d %s %d %s' % (10 ** 7, ''.join(map(str, y)) or '-', len(far), ' '.join('%d %d %d' % g for g in far)))
        mine.append(epoch(far[::-1], Old(y, []))[0] + 1)
    out = subprocess.run([exe, '-frames'], input='\n'.join(lines) + '\n', capture_output=True, text=True).stdout.split()
    same = sum(a == str(b) for a, b in zip(out, mine)); ok &= same == len(mine) == len(out)
    print('random counters: passes to the overflow equal in %d of %d' % (same, len(mine)))
    return ok


if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'check'
    if what == 'check':
        good = check(); print('OK' if good else 'FAILED'); sys.exit(0 if good else 1)
    t0 = time.time()
    for t, gs, used in overflows(sys.argv[2], int(sys.argv[3])):
        if what == 'run':
            print('overflow at pass %s, old tape %s, %d group runs, %.1f s' % (
                num(t), 'used up' if used else 'NOT USED UP', len(gs), time.time() - t0), flush=True)
            if '-words' in sys.argv:
                print('  ' + show(gs))
        else:
            n, cl = clusters(gs); deepest = collections.OrderedDict()
            for i, c in cl:
                if len(c) > 1:
                    deepest[' '.join(c)] = i
            print('overflow at pass %s, %d tokens besides W; deepest place of each cluster:' % (num(t), n))
            for c, i in sorted(deepest.items(), key=lambda x: -x[1])[:6]:
                print('  token %d: %s' % (i, c))
