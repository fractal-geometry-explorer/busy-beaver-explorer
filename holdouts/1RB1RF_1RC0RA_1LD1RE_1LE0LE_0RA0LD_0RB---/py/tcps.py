#!/usr/bin/env python3
"""Token-level n-gram closed position set.
Tape cells are tokens 0, 1 and S, where S stands for (10)^m with any m >= K.  Both sides of the head are kept
near cell first; in that order a unit 10 reads (0,1) on the left side and (1,0) on the right side.
A configuration is (left window of NL tokens, state, head bit, right window of NR tokens); beyond the windows the
tape is any token string all of whose windows are recorded grams.
usage: tcps.py MACHINE K NL NR T [MAXCONF]   (start from the real configuration after T steps)
"""
import sys
from collections import deque

S = 2


def parse(m):
    tm = {}
    for i, part in enumerate(m.split('_')):
        for b in (0, 1):
            t = part[3 * b:3 * b + 3]
            tm[(i, b)] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm


def normalize(seq, u, K):
    """seq: list near first; u: the unit read near first.  Merge units into S near the near end."""
    u0, u1 = u
    changed = True
    while changed:
        changed = False
        n = min(len(seq), 2 * K + 6)
        i = 0
        while i < n:
            if seq[i] == S:
                if i + 1 < len(seq) and seq[i + 1] == S:
                    del seq[i + 1]; changed = True; break
                if i + 2 < len(seq) and seq[i + 1] == u0 and seq[i + 2] == u1:
                    del seq[i + 1:i + 3]; changed = True; break
                if i >= 2 and seq[i - 2] == u0 and seq[i - 1] == u1:
                    del seq[i - 2:i]; changed = True; break
            elif seq[i] == u0:
                j = i; c = 0
                while j + 1 < len(seq) and seq[j] == u0 and seq[j + 1] == u1:
                    j += 2; c += 1
                if c >= K:
                    seq[i:j] = [S]; changed = True; break
            i += 1
    return seq


def tokens_of(bits, u, K):
    """full normalisation of a raw near-first bit list"""
    out = []; i = 0; n = len(bits); u0, u1 = u
    while i < n:
        j = i; c = 0
        while j + 1 < n and bits[j] == u0 and bits[j + 1] == u1:
            j += 2; c += 1
        if c >= K:
            out.append(S); i = j
        else:
            out.append(bits[i]); i += 1
    return out


class CPS:
    def __init__(self, tm, K, NL, NR):
        self.tm = tm; self.K = K; self.N = (NL, NR)
        self.unit = ((0, 1), (1, 0))
        self.grams = (set(), set())
        self.bykey = ({}, {})          # key (N-1 tokens) -> set of next tokens
        self.waiters = ({}, {})        # key -> list of continuations
        self.confs = {}                # conf -> parent
        self.queue = deque()
        self.halt = None

    def see(self, side, g):
        if g in self.grams[side]: return
        self.grams[side].add(g)
        key = g[:-1]; x = g[-1]
        d = self.bykey[side].setdefault(key, set())
        if x not in d:
            d.add(x)
            for w in self.waiters[side].get(key, ()):
                self.resume(w, x)

    def add(self, c, par):
        if c not in self.confs:
            self.confs[c] = par; self.queue.append(c)

    # a pending job: a pair of sequences (left, right) that still need tokens.  job = (state, head, L, R, par)
    def finish(self, st, hd, L, R, par):
        """L, R near-first lists, normalised, possibly too long or too short.  Record dropped grams, glue missing."""
        NL, NR = self.N
        for side, seq, n in ((0, L, NL), (1, R, NR)):
            if len(seq) > n:
                for off in range(1, len(seq) - n + 1):
                    self.see(side, tuple(seq[off:off + n]))
        # glue if short
        for side, seq, n in ((0, L, NL), (1, R, NR)):
            if len(seq) < n:
                key = tuple(seq[len(seq) - (n - 1):]) if len(seq) >= n - 1 else None
                if key is None:
                    raise RuntimeError('window too short to glue: %r' % (seq,))
                w = (st, hd, tuple(L), tuple(R), par, side)
                self.waiters[side].setdefault(key, []).append(w)
                for x in list(self.bykey[side].get(key, ())):
                    self.resume(w, x)
                return
        self.add((tuple(L[:NL]), st, hd, tuple(R[:NR])), par)

    def resume(self, w, x):
        if w[0] == 'step':
            _, c, L, R, side = w
            if side == 0: self.do_step(c, list(L) + [x], list(R))
            else: self.do_step(c, list(L), list(R) + [x])
            return
        st, hd, L, R, par, side = w
        if side == 0: self.finish(st, hd, list(L) + [x], list(R), par)
        else: self.finish(st, hd, list(L), list(R) + [x], par)

    def step(self, c):
        L, st, hd, R = c
        if self.tm[(st, hd)] is None:
            self.halt = c; return
        self.do_step(c, list(L), list(R))

    def do_step(self, c, L, R):
        st, hd = c[1], c[2]
        w, d, ns = self.tm[(st, hd)]
        K = self.K
        if d > 0: src, dst, si, di = R, L, 1, 0
        else: src, dst, si, di = L, R, 0, 1
        n = self.N[di]
        for off in range(0, len(dst) - n + 1):
            self.see(di, tuple(dst[off:off + n]))
        nd = normalize([w] + list(dst), self.unit[di], K)
        if len(nd) < n:
            # the write merged tokens: extend the old window first, with a key of old tokens
            key = tuple(dst[len(dst) - (n - 1):])
            wt = ('step', c, tuple(L), tuple(R), di)
            self.waiters[di].setdefault(key, []).append(wt)
            for x in list(self.bykey[di].get(key, ())):
                self.resume(wt, x)
            return
        u = self.unit[si]
        if src[0] == S:
            alts = [[u[1], S] + src[1:], [u[1]] + list(u) * (K - 1) + src[1:]]
            nh = u[0]
        else:
            alts = [src[1:]]; nh = src[0]
        for a in alts:
            a2 = list(a)
            if di == 0: self.finish(ns, nh, list(nd), a2, c)
            else: self.finish(ns, nh, a2, list(nd), c)

    def seed(self, T):
        tape = {}; p = 0; st = 0; lo = hi = 0
        for t in range(T):
            r = tape.get(p, 0); tr = self.tm[(st, r)]
            if tr is None: raise RuntimeError('halts before T')
            tape[p] = tr[0]; p += tr[1]; st = tr[2]; lo = min(lo, p); hi = max(hi, p)
        NL, NR = self.N; K = self.K
        pad = 4 * (NL + NR) * (K + 1)
        Lb = [tape.get(i, 0) for i in range(p - 1, lo - pad, -1)]
        Rb = [tape.get(i, 0) for i in range(p + 1, hi + pad)]
        Lt = tokens_of(Lb, self.unit[0], K); Rt = tokens_of(Rb, self.unit[1], K)
        for side, seq, n in ((0, Lt, NL), (1, Rt, NR)):
            for off in range(0, len(seq) - n):
                self.see(side, tuple(seq[off:off + n]))
            self.see(side, tuple([0] * n))
        self.add((tuple(Lt[:NL]), st, tape.get(p, 0), tuple(Rt[:NR])), None)

    def run(self, maxconf):
        n = 0
        while self.queue and self.halt is None:
            c = self.queue.popleft(); n += 1
            self.step(c)
            if len(self.confs) > maxconf: return 'LIMIT'
            if n % 200000 == 0:
                print('processed', n, 'confs', len(self.confs), 'grams', len(self.grams[0]), len(self.grams[1]), file=sys.stderr, flush=True)
        return 'UNKNOWN' if self.halt is not None else 'NONHALT'


def show(c):
    L, st, hd, R = c
    f = lambda t: 'S' if t == S else str(t)
    return ''.join(f(t) for t in reversed(L)) + ' ' + 'ABCDEF'[st] + str(hd) + ' ' + ''.join(f(t) for t in R)


if __name__ == '__main__':
    m = sys.argv[1]; K, NL, NR, T = map(int, sys.argv[2:6])
    maxconf = int(float(sys.argv[6])) if len(sys.argv) > 6 else 2000000
    cps = CPS(parse(m), K, NL, NR)
    cps.seed(T)
    res = cps.run(maxconf)
    print('result', res, 'confs', len(cps.confs), 'grams', len(cps.grams[0]), len(cps.grams[1]))
    if cps.halt is not None:
        chain = []; c = cps.halt
        while c is not None:
            chain.append(c); c = cps.confs[c]
        print('derivation', len(chain))
        for c in chain[::-1][-int(sys.argv[7]) if len(sys.argv) > 7 else -60:]:
            print(show(c))
