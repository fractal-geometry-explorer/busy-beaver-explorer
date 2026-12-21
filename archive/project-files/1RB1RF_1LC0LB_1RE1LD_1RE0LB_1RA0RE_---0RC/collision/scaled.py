"""Scaled collision study: the real epoch dynamics with the zero run cut to Zs words."""
import sys
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import mode_run, CYC, GF, I0, T0
import epochproof as EP
T = {'A':[(1,1,'B'),(1,1,'F')],'B':[(1,-1,'C'),(0,-1,'B')],'C':[(1,1,'E'),(1,-1,'D')],
     'D':[(1,1,'E'),(0,-1,'B')],'E':[(1,1,'A'),(0,1,'E')],'F':[None,(0,1,'C')]}
ROW = '1001'; ZW = '0110'
DIG = {0: '0110', 1: '0010', 2: '1110'}
class Halt(Exception): pass
SAT = '1100' * 4 + '1101'
AD = {'1000': 0, '1001': 1, '1011': 2}; DA = {v: k for k, v in AD.items()}
def sendS(X, m, st):
    """one send entering X in state st; behind X: row^m, 1, blank (m >= 0), or blank only (m is None)"""
    t = bytearray(int(ch) for ch in X); h = 0; s = 0
    while h >= 0:
        if h == len(t):
            if m is None: t += bytearray(4)
            elif st == 'F':
                m += 1; st = 'C'; h = len(t) - 1; continue   # row trip
            elif m == 0: t += bytearray([1, 0, 0, 0]); m = None
            else: t += bytearray([1, 0, 0, 1]); m -= 1
        o = T[st][t[h]]
        if o is None: raise Halt((X, st, h))
        t[h], d, st = o[0], o[1], o[2]; h += d; s += 1
        if s > 5 * 10 ** 7: raise Halt('long send')
    Xo = ''.join(map(str, t))
    if m is None:
        Xo = Xo.rstrip('0')
        while len(Xo) % 4: Xo += '0'
        if Xo.endswith('1000'): Xo = Xo[:-4]; m = 0
    if m is not None:
        while Xo.endswith(ROW): Xo = Xo[:-4]; m += 1
    assert st in 'BD', st
    return Xo, m, st
def numwords(u, Z):
    out = []
    for _ in range(Z): out.append(DIG[u % 3]); u //= 3
    assert u == 0
    return ''.join(out)
def esends(X, m, n):
    """n E-sends with cycle jumps (X keeps its length class; detect a repeat of X)"""
    seen = {}; i = 0
    while i < n:
        if X in seen:
            j, mj = seen[X]; per = i - j; dm = m - mj
            q = (n - i) // per
            if q: m += q * dm; i += q * per; seen = {}
            if i >= n: break
        seen[X] = (i, m)
        X, m, _ = sendS(X, m, 'E'); i += 1
    return X, m
def asends(X, m, Z, x):
    """x A-sends on a block whose first Z words are digits (X must start with Z digit words)"""
    digs = X[:4 * Z]; rest = X[4 * Z:]
    inv = {v: k for k, v in DIG.items()}
    ws = [digs[4 * i:4 * i + 4] for i in range(Z)]
    if all(wd in inv for wd in ws):
        u = sum(inv[wd] * 3 ** i for i, wd in enumerate(ws))
        tot = u + x; carries = tot // 3 ** Z; u = tot % 3 ** Z
        Xe = rest; done = 0
        while done < carries:
            if Xe.startswith(SAT) and all(Xe[j:j+4] in AD for j in range(len(SAT), len(Xe), 4)):
                ds = [AD[Xe[j:j+4]] for j in range(len(SAT), len(Xe), 4)]
                k = carries - done; i = 0
                while k:
                    if i == len(ds): ds.append(1); m -= 1; assert m >= 0
                    tot = ds[i] + k; ds[i] = tot % 3; k = tot // 3; i += 1
                Xe = SAT + ''.join(DA[d] for d in ds)
                while Xe.endswith(ROW): Xe = Xe[:-4]; m += 1
                break
            k = carries - done
            if k > 20:
                import subprocess
                out = subprocess.run(['/tmp/col/carry'], input='%d %d %s' % (Z, k, Xe), capture_output=True, text=True).stdout.split()
                assert len(out) == 2, out
                Xe = out[0]; m += int(out[1]); assert m >= 0; break  # carries never reach the row end here
            Xe2, m, _ = sendS('1110' * Z + Xe, m, 'A')
            assert Xe2.startswith(ZW * Z), Xe2[:4*Z]
            Xe = Xe2[4 * Z:]; done += 1
        return numwords(u, Z) + Xe, m, carries
    # digits region not clean: concrete
    for _ in range(x): X, m, _ = sendS(X, m, 'A')
    return X, m, None
def show(X, Z):
    return ' '.join(X[j:j + 4] for j in range(0, len(X), 4))
def run(Zs, w0, w1, end_x, m, G):
    X = ZW * Zs + end_x
    for w in range(w0, w1 + 1):
        a, e, fin = mode_run(tuple(int(ch) for ch in G + T0 + I0), 'E', 3 * 2 ** (w - 1))
        X, m = esends(X, m, e)
        X, m, car = asends(X, m, Zs, a)
        t = ''.join(map(str, fin[28:44]))
        a0, E, fin = mode_run(tuple(int(ch) for ch in GF + t + I0), 'A', 3 * 2 ** w)
        X, m, car2 = asends(X, m, Zs, a0)
        X, m = esends(X, m, E)
        G = ''.join(map(str, fin[:28]))
        print(w, 'carries', car, car2, 'len', len(X) // 4, 'row', m, '|', show(X[4*Zs:], 0)[:160], flush=True)
if __name__ == '__main__':
    Zs = int(sys.argv[1]); w0 = int(sys.argv[2]); w1 = int(sys.argv[3])
    # the real state at the start of E-mode of w0, from the epoch model, with the zero run cut to Zs
    import io, contextlib
    st = {}
    G = EP.G13; Z = 2643; end = ('plain',)
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf): log = EP.run(w0 - 1)
    w_, Z_, end_, info = log[-1]
    _, k, i, mm = end_
    # G at the start of E-mode of w0: recompute by rerunning the window part
    G = EP.G13
    for w in range(13, w0):
        a, e, fin = mode_run(tuple(int(ch) for ch in G + T0 + I0), 'E', 3 * 2 ** (w - 1))
        t = ''.join(map(str, fin[28:44]))
        a0, E, fin = mode_run(tuple(int(ch) for ch in GF + t + I0), 'A', 3 * 2 ** w)
        G = ''.join(map(str, fin[:28]))
    run(Zs, w0, w1, CYC[k][0][i], mm, G)
