"""p-adic precision profile of the Lean-proved integer maps (tools/sweep/maps).

For states on the real orbit, replace one big variable v by v + j*p^K (digits >= K changed, low K digits kept)
and count the steps until the branch labels of the two orbits differ. If the map reads p-adic digits from the low
end at c digits per step, divergence comes after about K/c steps; if it never comes (within the limit), the low K
digits alone decide the branches for a long time (a #136-type, 1-Lipschitz regime) or the variable is not read.
usage: python3 profile.py [SLUG ...]
"""
import sys, os, random, statistics
sys.path.insert(0, __import__('os').environ.get('SWEEP', 'tools/sweep'))
sys.set_int_max_str_digits(0)
import engine
from maps._common import Stuck

def orbit_samples(m, nmax=20000, minbits=120, want=12, maxbits=4000):
    s = engine.to_mpz(m.START); out = []
    for i in range(nmax):
        try:
            r = m.step(s)
        except Stuck:
            break
        s2, lab = r
        if s2 is None: break
        s = s2
        big = [k for k, x in enumerate(s) if not isinstance(x, (str, bool, tuple)) and int(x).bit_length() >= minbits]
        if big and i > 50 and max(int(s[k]).bit_length() for k in big) < maxbits:
            out.append((i, s))
    if len(out) > want:
        step = len(out) // want
        out = out[::step][:want]
    return out

def labels(m, s, n):
    res = []
    for _ in range(n):
        try:
            r = m.step(s)
        except Stuck:
            res.append('STUCK'); break
        s, lab = r
        res.append(lab)
        if s is None: break
    return res

def diverge(m, s, k, p, K, j, lim):
    v = s[k]
    s2 = list(s); s2[k] = v + j * p ** K; s2 = tuple(s2)
    a = labels(m, s, lim); b = labels(m, s2, lim)
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y: return i
    return lim if len(a) == len(b) else min(len(a), len(b))

def profile(slug, Ks=(12, 24, 40), lim=400):
    m = engine.load(slug)
    samp = orbit_samples(m)
    rows = {}
    for (i, s) in samp:
        for k, x in enumerate(s):
            if isinstance(x, (str, bool, tuple)): continue
            bl = int(x).bit_length()
            if bl < 120: continue
            for p in (2, 3):
                for K in Ks:
                    if p ** K * 2 ** 16 > x: continue
                    ds = [diverge(m, s, k, p, K, j, lim) for j in (1, 2, 5, 7)]
                    rows.setdefault((m.VARS[k] if k < len(m.VARS) else str(k), p, K), []).append(min(ds))
    return m, len(samp), rows

if __name__ == '__main__':
    sl = sys.argv[1:] or engine.slugs()
    for slug in sl:
        try:
            m, n, rows = profile(slug)
        except Exception as e:
            print(slug, 'ERROR', repr(e)[:100]); continue
        parts = []
        for (v, p, K), ds in sorted(rows.items()):
            md = statistics.median(ds)
            parts.append(f"{v}:p{p}K{K}->{md:g}")
        print(slug[2:], getattr(m, 'KIND', ''), f"samples={n}", ' '.join(parts), flush=True)
