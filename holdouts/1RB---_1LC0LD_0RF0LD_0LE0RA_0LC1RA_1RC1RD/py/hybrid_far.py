"""Far run of the hybrid E-event orbit of 1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD (14 December 2026,
brainstorm-50-dec14 item 31).

The orbit of the map of py/emap.py (`step`, the map of lean/Map.lean) from (1, 0), with gmpy2 (pip install gmpy2).
A region start (Z_k with k = 0 or n < 12k + 12) is where the map is not defined, so where the hybrid run of
lean/Hybrid.lean would fall back to machine steps; the program counts them and stops at the first one.
Records per decade of passes: Z-events, the largest k, and the tightest margin log2(n) - log2(12k+12) at a Z-event.

    python3 py/hybrid_far.py TARGET_PASSES [SECONDS]     (under longrun, resumes from $LR_CKPT/state.pkl)"""
import os, sys, time, hashlib
from gmpy2 import mpz, to_binary, from_binary
try:
    import longrun
except ImportError:
    longrun = None
CX = [24, 15, -2, 13, 4, 27, 18, 1]
CY = [24, 15, -2, 21, 12, -5, 10, 1]
TARGET = int(float(sys.argv[1]))

def fresh():
    return dict(i=0, f='1', k=0, n=to_binary(mpz(0)), stuck=[], zs=0, phases=0, kmax=0, dec={}, minlog=None, minat=None)

def main():
    secs = float(sys.argv[2]) if len(sys.argv) > 2 else 1e18
    st = longrun.load(default=fresh()) if longrun else fresh()
    f, k, n, i = st['f'], st['k'], from_binary(st['n']), st['i']
    zs, phases, kmax, dec = st['zs'], st['phases'], st['kmax'], st['dec']
    t0 = tlast = time.time()
    def save(final=False):
        st.update(i=i, f=f, k=k, n=to_binary(n), zs=zs, phases=phases, kmax=kmax, dec=dec)
        dig = hashlib.sha256(st['n']).hexdigest()[:16]
        line = (f"pass {i}: tail {f}{k}, n has {int(n.bit_length()*0.30103)+1} digits (sha {dig}); Z-events {zs}, "
                f"kmax {kmax}, stuck {len(st['stuck'])}, tightest Z margin 2^{st['minlog']} at {st['minat']}")
        if longrun: longrun.save(st, progress=line)
        print(line, flush=True)
    while i < TARGET:
        if f == '1':
            if n & 1: f, n = 'X', (3 * n + 1) >> 1
            else: n = (3 * n + 6) >> 1
        elif f == 'Z':
            zs += 1
            d10 = len(str(i)) - 1 if i else 0
            m = n.bit_length() - (12 * k + 12).bit_length()
            e = dec.setdefault(d10, [0, 0, None])
            e[0] += 1; e[1] = max(e[1], k); e[2] = m if e[2] is None else min(e[2], m)
            if st['minlog'] is None or m < st['minlog']:
                st['minlog'] = m; st['minat'] = (i, k, int(n) if n.bit_length() < 100 else 'big')
            if k == 0 or n < 12 * k + 12:
                st['stuck'].append((i, k, int(n)))
                print('STUCK', i, k, int(n), flush=True); save(); return 0
            d = 6 * ((3 * k - 2) // 2)
            if n & 1: f, k, n = 'X', 0, (3 * n - d - 5) >> 1
            else: f, k, n = '1', 0, (3 * n - d) >> 1
        else:
            r = int(n & 7)
            if f == 'X':
                c = CX[r]
                if r == 7: g = ('X', 3 * k // 2 + 3) if k % 2 == 0 else ('Z', (3 * k + 1) // 2)
                else:
                    g = (('Y', k - 1) if k >= 1 else None, ('Y', k), ('X', k + 1), ('X', k), ('X', k + 1),
                         ('Y', k - 2) if k >= 2 else None, ('Y', k - 1) if k >= 1 else None)[r]
                if g is None:
                    g = ('1', 0) if r != 5 or k == 1 else ('X', 0)
                    if r == 5 and k == 0: c = 19
            else:
                c = CY[r]
                if r == 2: g = ('X', 3 * k // 2 + 3) if k % 2 == 0 else ('Z', (3 * k + 1) // 2)
                else:
                    g = (('Y', k - 2) if k >= 2 else None, ('Y', k - 1) if k >= 1 else None, None,
                         ('Y', k - 1) if k >= 1 else None, ('Y', k), ('X', k + 1), ('X', k), ('X', k + 1))[r]
                if g is None:
                    g = ('1', 0) if r != 0 or k == 1 else ('X', 0)
                    if r == 0 and k == 0: c = 16
            if g[0] == '1': phases += 1
            f, k = g; n = (9 * n + c) >> 3
            if k > kmax: kmax = k
        i += 1
        if i & 0xffff == 0:
            now = time.time()
            if now - tlast > 300: save(); tlast = now
            if now - t0 > secs: save(); return 10
    save(); return 0

if __name__ == '__main__':
    sys.exit(main())
