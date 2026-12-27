"""Collisions of two units when the phase words from the left are restricted to those the run shows.
Input: a pickle (W, V) of phasewords.py: W = phase words (since the birth of a unit, at most 16 letters; A = the head
arrives in state A, x = the other phase), V = lone (cluster, side of the head, history).  Of V only the units of
onebody.py are used, unless ALLUNITS=1.  Every two of them are put at every gap from 10 to 13.  The left end of a group
may receive the letter x after the history h only if the last n letters of h+x occur in W; a piece that comes free on
the right (gap longer than GMAX, an environment variable, default 13; use the same value in phasewords.py) starts
with an empty history.
usage: GMAX=25 python3 collisions.py words.pkl N [MAXSTATES] [ROUNDS]"""
import sys, os, collections, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import twobody as t, onebody
from macro import Halt, TooFar
G = int(os.environ.get("GMAX", "13")); st = lambda c: ''.join(map(str, c)); L = lambda s: 'A' if s == 0 else 'x'
def show(s):
    o = ''
    for i, c in enumerate(s[0]):
        a = 'ABCD'[s[4]]
        o += (('>' + a + '>') if i == s[2] and s[3] == 'L' else '') + st(c) + (('<' + a + '<') if i == s[2] and s[3] == 'R' else '') + (' %d ' % s[1][i] if i < len(s[1]) else '')
    return o
def main():
    W, V = pickle.load(open(sys.argv[1], 'rb')); n = int(sys.argv[2]); lim = int(sys.argv[3]) if len(sys.argv) > 3 else 10**6
    rounds = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    F = {w[-n:] for w in W}; F |= {w[:i] for w in F if len(w) < n for i in range(1, len(w))}
    ok = lambda h, x: (h + x)[-n:] in F
    nx = lambda h, x: (h + x)[-(n - 1):]
    if not os.environ.get('ALLUNITS'):
        U = onebody.closure([(bytes([1, 1, 1, 0, 0]), 'L')], 1000)[0]; V = {v for v in V if v[:2] in U}
    V = {(c, s, h[-(n - 1):]) for c, s, h in V}; done = set()
    par = {}; memo = {}; q = collections.deque(); halts = []; out = set(); far = 0
    def put(s, h, src):
        if (s, h) not in par: par[(s, h)] = src; q.append((s, h))
    def enter(c, gg, h, src):
        for hd in t.heads(c, 'L'):
            x = L(hd[2])
            if ok(h, x): put((c, gg) + hd, nx(h, x), src)
    for rd in range(rounds):
        fresh = V - done; pairs = [(a, b) for a in V for b in {(c, s) for c, s, _ in V}] if rd == 0 else \
            [(a, b) for a in V for b in {(c, s) for c, s, _ in V} if a in fresh or b in freshcs]
        for (c1, s1, h), (c2, s2) in pairs:
            for g in range(10, 14):
                par_even = t.par_ok(c1[-1], c2[0], g); cg = (c1, c2), (g,)
                if s1 == s2 and par_even:
                    if s1 == 'L': enter(*cg, h, None)
                    else:
                        for hd in t.heads(cg[0], 'R'): put(cg + hd, h, None)
                elif s1 == 'R' and s2 == 'L' and not par_even:
                    for s in ((0, 1) if c2[0] == 0 else (0, 3)): put(cg + (1, 'L', s), h, None)
                    put(cg + (0, 'R', 2 if c1[-1] == 0 else 1), h, None)
        done |= V; n0 = len(par)
        while q and len(par) < lim:
            s, h = q.popleft()
            r = memo.get(s)
            if r is None:
                try: r = t.succ(s)
                except Halt: r = 'H'
                except TooFar: r = 'F'
                memo[s] = r
            if r == 'H': halts.append((s, h)); continue
            if r == 'F': far += 1; continue
            cl, g, w = r
            if not cl: continue
            for i, (c, gg, ww) in enumerate(t.split(cl, g, w, G)):
                h2 = h if i == 0 else ''
                if ww in ('L', 'R'):
                    if len(c) == 1: out.add((c[0], ww, h2))
                    if ww == 'L': enter(c, gg, h2, (s, h))
                    else:
                        for hd in t.heads(c, 'R'): put((c, gg) + hd, h2, (s, h))
                else:
                    hd = ww[1]
                    if len(c) == 1: out.add((c[0], hd[1], h2))
                    if hd[1] == 'L' and hd[0] == 0:
                        if ok(h2, L(hd[2])): put((c, gg) + hd, nx(h2, L(hd[2])), (s, h))
                    else: put((c, gg) + hd, h2, (s, h))
        new = out - V; cs = {(c, s) for c, s, _ in V}; freshcs = {(c, s) for c, s, _ in out} - cs
        print('n=%d round %d: %d words, %d lone units (%d without history); states %d, open %d, halts %d, too far %d; new lone units %d (%d without history), longest %d, table %d'
              % (n, rd + 1, len(F), len(V), len(cs), len(par), len(q), len(halts), far, len(new), len(freshcs), max(len(c) for c, s, h in out), len(t.MEMO)), flush=True)
        if q or halts: break
        V |= out
        if not new: print('CLOSED'); break
    if halts:
        x = min(halts, key=lambda z: len(show(z[0]))); tr = []
        while x: tr.append(show(x[0]) + '   [' + x[1] + ']'); x = par[x]
        print('halting path, %d meetings' % len(tr)); print('\n'.join(tr[::-1]))
main()
