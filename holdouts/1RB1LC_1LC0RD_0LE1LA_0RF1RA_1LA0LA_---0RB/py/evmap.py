"""Event map of 1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB, a direct port of `evT`/`arr`/`event` in
lean/Events.lean (Side = list of (zeros, ones) runs, nearest the head first; here stored REVERSED, nearest last,
so pop/push are O(1)).  Plus an era skip for chains of `odd` events (a pure composition of `odd`).

usage: python3 evmap.py validate            # compare with the plain machine on the first anchors
       python3 evmap.py run SECONDS [plain]  # run the event orbit, print progress
"""
import sys, time

# ---- sides: python list, nearest run LAST.  run = [g, b]
def hd(s):
    i = len(s) - 1
    while i >= 0:
        g, b = s[i]
        if g > 0: return False
        if b > 0: return True
        i -= 1
    return False

def pop(s):  # returns new list (copy-on-write avoided: we mutate a copy)
    s = list(s)
    while s:
        g, b = s[-1]
        if g > 0: s[-1] = (g - 1, b); return s
        if b >= 2: s[-1] = (0, b - 1); return s
        if b == 1: s.pop(); return s
        s.pop()
    return s

def push1s(n, s):
    s = list(s)
    if s and s[-1][0] == 0:
        s[-1] = (0, s[-1][1] + n); return s
    if n == 0: return s
    s.append((0, n)); return s

def push0s(n, s):
    s = list(s)
    if not s: return s
    g, b = s[-1]; s[-1] = (g + n, b); return s

def arr(l, Z):
    # Z nearest last
    Z = list(Z)
    while True:
        if not Z: return (l, 'C', [(1, 3)])
        g, b = Z[-1]
        if g == 1 and b >= 2:
            Z.pop(); l = push1s(b, push0s(1, l)); continue
        if g == 2:
            Z.pop(); Z.append((1, b + 3)); return (l, 'C', Z)
        if g >= 3:
            Z.pop(); Z.append((g - 2, b)); Z.append((1, 3)); return (l, 'C', Z)
        return None

STATS = {}
def evT(Y, m, c, Z, skip=True):
    def tag(t): STATS[t] = STATS.get(t, 0) + 1
    if hd(Y): return None
    if m == 0:
        if hd(pop(Y)):
            pY = pop(Y)
            if pY and pY[-1][0] == 0:
                a = pY[-1][1]; Yp = pY[:-1]
                if hd(Yp): return None
                if a % 2 == 0:
                    tag('zeroE')
                    if 2 <= a and 2 <= c:
                        return arr(push1s(c, push0s(1, push1s(a, pop(Yp)))), Z)
                    return None
                tag('zeroO')
                return (pop(Yp), 'C', Z + [(1, c), (1, a + 1)])
            return None
        tag('zero')
        if 3 <= c: return arr(push1s(c - 3, push0s(3, push1s(1, pop(pop(Y))))), Z)
        return None
    if m == 1:
        if hd(pop(Y)):
            pY = pop(Y)
            if pY and pY[-1][0] == 0:
                a = pY[-1][1]; Yp = pY[:-1]
                if hd(Yp): return None
                if a % 2 == 0:
                    tag('oneE')
                    if 2 <= a and 2 <= c:
                        return arr(push1s(c, push0s(1, push1s(a + 1, pop(Yp)))), Z)
                    return None
                tag('oneO')
                return (pop(Yp), 'C', Z + [(1, c), (1, a + 2)])
            return None
        tag('one')
        if 2 <= c: return arr(push1s(c, push0s(1, push1s(1, pop(pop(Y))))), Z)
        return None
    if m % 2 == 1:
        if not Y:
            tag('fold')
            return ([(0, 1)], 'C', Z + [(1, c + 3 * (m // 2))])
        if skip:
            # chain of odd events: each pops one 0 off Y's nearest gap g (Y nearest is (g>=1,b) since hd Y false)
            g, b = Y[-1]
            k = min(g, (m - 1) // 2)  # events while gap has zeros left and m>=3
            # after k-1 events the gap still has >=1 zero; the k-th event pops the last needed zero
            # composition: Y -> Y with gap g-k, then push1s(m-2k)
            if k >= 1:
                tag('odd'); STATS['oddchain'] = STATS.get('oddchain', 0) + k - 1
                Y2 = list(Y); Y2[-1] = (g - k, b)
                if g - k == 0:
                    # gap emptied: ones merge with block b
                    Y2.pop(); Y2.append((0, b + m - 2 * k)) if True else None
                    # push1s on (0,b): (0,b+n)
                    return (Y2, 'C', Z + [(1, c + 3 * k)]), k
                return (push1s(m - 2 * k, Y2), 'C', Z + [(1, c + 3 * k)]), k
        tag('odd')
        return (push1s(m - 2, pop(Y)), 'C', Z + [(1, c + 3)])
    if hd(pop(Y)) or hd(pop(pop(Y))):
        tag('shift')
        return (pop(Y), 'C', Z + [(2, c), (1, m - 1)])
    if m == 2:
        tag('two')
        return (push0s(2, push1s(2, pop(pop(pop(Y))))), 'C', Z + [(1, c + 1)])
    tag('split')
    return (push1s(m % 4, push0s(3, push1s(m // 4, pop(pop(pop(Y)))))), 'C', Z + [(1, c + 3 * (m // 4))])

def event(s, skip=True):
    l, q, r = s
    if q != 'C' or not r or r[-1][0] != 1: return None, 0
    c = r[-1][1]; Z = r[:-1]
    if l and l[-1][0] == 0:
        res = evT(l[:-1], l[-1][1], c, Z, skip)
    else:
        res = evT(l, 0, c, Z, skip)
    if res is None: return None, 0
    if isinstance(res, tuple) and len(res) == 2 and isinstance(res[1], int) and not isinstance(res[0], str):
        return res
    return res, 1

FIRST = ([(0, 1)], 'C', [(1, 3)])

def expand(s, W=None):
    """configuration as (left cells nearest-first, state, right cells nearest-first), finite."""
    l, q, r = s
    def cells(side):
        out = []
        for g, b in reversed(side):
            out += [0] * g + [1] * b
        return out
    return cells(l), q, cells(r)

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'run':
        T = float(sys.argv[2]); skip = not (len(sys.argv) > 3 and sys.argv[3] == 'plain')
        s = FIRST; n = 0; ev = 0; t0 = time.time(); last = t0
        while True:
            s2, k = event(s, skip)
            if s2 is None:
                print('UNMODELLED anchor after', n, 'lean events:', s); break
            s = s2; n += k; ev += 1
            if time.time() - last > 10 or time.time() - t0 > T:
                last = time.time()
                c = s[2][-1][1] if s[2] else 0
                print('t=%.0f events=%d calls=%d log10(c)=%.1f runsL=%d runsR=%d' % (last - t0, n, ev, c.bit_length()*0.30103, len(s[0]), len(s[2])), flush=True)
                if last - t0 > T: break

def validate(maxsteps=30_000_000):
    """Run the plain machine from blank tape; check that the event states appear in order (as full tapes in state C)."""
    M = "1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB".split('_')
    tr = {}
    for i, st in enumerate(M):
        for r in (0, 1):
            t = st[3 * r:3 * r + 3]
            tr[(i, r)] = None if t[2] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    tape = bytearray(1 << 26); pos = 1 << 25; q = 0; n = 0
    s = FIRST; k = 0; matched = 0
    def key(s):
        l, qq, r = expand(s)
        return bytes(l), bytes(r)
    target = key(s); tq = 2
    while n < maxsteps:
        if q == tq:
            # compare
            lo = target[0]; ro = target[1]
            ok = True
            for i, v in enumerate(ro):
                if tape[pos + i] != v: ok = False; break
            if ok:
                for i, v in enumerate(lo):
                    if tape[pos - 1 - i] != v: ok = False; break
            if ok and tape[pos + len(ro):pos + len(ro) + 64].count(1) == 0 and tape[pos - len(lo) - 64:pos - len(lo)].count(1) == 0:
                # exact (blank beyond within window; machine tape is within n cells anyway)
                matched += 1
                s, kk = event(s, True); k += kk
                if s is None: print('unmodelled'); break
                target = key(s)
                if len(target[0]) + len(target[1]) > (1 << 24): break
        t = tr[(q, tape[pos])]
        if t is None: print('HALT'); break
        tape[pos] = t[0]; pos += t[1]; q = t[2]; n += 1
    print('validated %d event states (%d lean events) in %d raw steps; next target sizes %d %d' % (matched, k, n, len(target[0]), len(target[1])))

if __name__ == '__main__' and sys.argv[1] == 'validate':
    validate(int(float(sys.argv[2])))
