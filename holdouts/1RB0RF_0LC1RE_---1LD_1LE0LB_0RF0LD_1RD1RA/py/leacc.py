"""Exact left-end round map for a 2-symbol TM, by extrapolation over cut-down tapes.

A left-end visit is a moment where the head is in state LQ strictly left of every 1 on the tape.  The tape between
the leftmost and rightmost 1 is parsed into seps/counts: s0 w^n0 s1 w^n1 ... sk (w a fixed word, greedy).
nxt(cfg) gives the next left-end visit, assuming the round is affine in every count >= T once its residue mod P is
fixed (checked on every new cut-down key with two increments), and the step count quadratic (Newton form; the
degree-2 assumption is tested by `validate`).
"""
import ctypes, os, sys, random
_here = os.path.dirname(os.path.abspath(__file__))
_so = os.path.join(os.environ.get('TMPDIR', '/tmp'), 'lesim_%d.so' % os.getuid())
if not os.path.exists(_so) or os.path.getmtime(_so) < os.path.getmtime(os.path.join(_here, 'lesim.c')):
    import subprocess
    subprocess.check_call(['gcc', '-O2', '-shared', '-fPIC', '-o', _so, os.path.join(_here, 'lesim.c')])
_lib = ctypes.CDLL(_so)
_lib.run_le.restype = ctypes.c_longlong
LL = ctypes.c_longlong

class Engine:
    def __init__(self, M, LQ='E', w='10', T=16, P=2, maxst=10**9):
        self.M = M.encode(); self.lq = ord(LQ) - 65; self.w = w; self.T = T; self.P = P; self.maxst = maxst
        self.cache = {}

    def parse(self, s):
        w = self.w; L = len(w); seps = ['']; cnt = []; j = 0
        while j < len(s):
            if s.startswith(w, j):
                n = 0
                while s.startswith(w, j): n += 1; j += L
                cnt.append(n); seps.append('')
            else:
                seps[-1] += s[j]; j += 1
        return tuple(seps), tuple(cnt)

    def build(self, seps, cnt):
        return seps[0] + ''.join(self.w * n + seps[i + 1] for i, n in enumerate(cnt))

    def raw(self, off, q, seps, cnt):
        """Run from a left-end config: head `off` cells left of the tape string, state q. Returns
        ('ok', (off,q,seps,cnt), steps) or ('halt', None, steps) or (err, None, steps)."""
        s = self.build(seps, cnt)
        pad = 50 + len(s) * 2 + 2000
        N = len(s) + 2 * pad + 4 * pad
        buf = (ctypes.c_ubyte * N)()
        base = 3 * pad
        for i, c in enumerate(s): buf[base + i] = (c == '1')
        pos = LL(base - off); qq = ctypes.c_int(q); mn = LL(base); mx = LL(base + len(s) - 1); st = LL(0)
        if '1' not in s: mn = LL(N); mx = LL(-1)
        # 'base' must be the leftmost 1 (s starts with 1 by construction)
        r = _lib.run_le(self.M, buf, LL(N), ctypes.byref(pos), ctypes.byref(qq), self.lq, LL(self.maxst),
                        ctypes.byref(mn), ctypes.byref(mx), ctypes.byref(st))
        if r == -1: return 'halt', None, st.value
        if r != 0: return ('overflow' if r == -2 else 'max'), None, st.value
        t = ''.join('1' if buf[i] else '0' for i in range(mn.value, mx.value + 1))
        sp, cn = self.parse(t)
        return 'ok', (mn.value - pos.value, qq.value, sp, cn), st.value

    def cut(self, cnt):
        T, P = self.T, self.P
        return tuple(n if n < T else T + (n - T) % P for n in cnt)

    def _base(self, key):
        if key in self.cache: return self.cache[key]
        off, q, seps, cnt = key
        st0, c0, s0 = self.raw(off, q, seps, cnt)
        if st0 != 'ok':
            res = (st0, c0, s0, None, None, None)
            self.cache[key] = res; return res
        big = [i for i, n in enumerate(cnt) if n >= self.T]
        P = self.P
        def run(dl):
            c = list(cnt)
            for i, d in dl: c[i] += d * P
            r = self.raw(off, q, seps, tuple(c))
            if r[0] != 'ok' or r[1][:3] != c0[:3] or len(r[1][3]) != len(c0[3]):
                raise ValueError('shape change %r %r -> %r / %r' % (key, dl, c0, r))
            return r
        grads = {}; sg = {}; sh = {}
        one = {}
        for i in big:
            r1 = run([(i, 1)]); r2 = run([(i, 2)])
            g = [b - a for a, b in zip(c0[3], r1[1][3])]
            g2 = [b - a for a, b in zip(r1[1][3], r2[1][3])]
            if g != g2: raise ValueError('not affine %r var %d' % (key, i))
            grads[i] = g; one[i] = r1[2]
            sg[i] = r1[2] - s0; sh[(i, i)] = r2[2] - 2 * r1[2] + s0
        for a in range(len(big)):
            for b in range(a + 1, len(big)):
                i, j = big[a], big[b]
                rij = run([(i, 1), (j, 1)])
                sh[(i, j)] = rij[2] - one[i] - one[j] + s0
        res = ('ok', c0, s0, grads, sg, sh)
        self.cache[key] = res
        return res

    def nxt(self, cfg):
        off, q, seps, cnt = cfg
        kc = self.cut(cnt)
        st, c0, s0, grads, sg, sh = self._base((off, q, seps, kc))
        if st != 'ok':
            if st == 'halt' and kc == cnt: return 'halt', None, s0
            if st == 'halt':
                # confirm on the real tape only if small enough
                return 'halt?', (off, q, seps, kc), s0
            return st, None, s0
        d = {i: (cnt[i] - kc[i]) // self.P for i in grads}
        out = list(c0[3])
        for i, g in grads.items():
            for j, c in enumerate(g): out[j] += c * d[i]
        steps = s0
        for i in grads: steps += sg[i] * d[i]
        for (i, j), h in sh.items():
            steps += h * (d[i] * (d[i] - 1) // 2 if i == j else d[i] * d[j])
        return 'ok', (c0[0], c0[1], c0[2], tuple(out)), steps

def first_visit(E, maxst=10**6):
    """Run from blank tape to the first left-end visit with a nonblank tape."""
    # blank start: emulate with an explicit tape
    import ctypes
    N = 4000; buf = (ctypes.c_ubyte * N)(); pos = LL(N // 2); qq = ctypes.c_int(0); mn = LL(N); mx = LL(-1); st = LL(0)
    tot = 0
    while True:
        r = _lib.run_le(E.M, buf, LL(N), ctypes.byref(pos), ctypes.byref(qq), E.lq, LL(maxst), ctypes.byref(mn),
                        ctypes.byref(mx), ctypes.byref(st))
        tot += st.value
        assert r == 0, r
        if mx.value >= mn.value:
            t = ''.join('1' if buf[i] else '0' for i in range(mn.value, mx.value + 1))
            sp, cn = E.parse(t)
            return (mn.value - pos.value, qq.value, sp, cn), tot
