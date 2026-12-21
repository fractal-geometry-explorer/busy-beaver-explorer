"""p-adic precision loss per step of the Lean-proved integer maps (tools/sweep/maps).
Perturb one big variable v -> v + j p^K; follow both orbits; precision = min over numeric components of the
p-adic valuation of their difference (inf if equal). Report the loss rate (K - precision)/steps over the steps
before the labels differ or precision hits 0 (or T steps), median over samples and j.
"""
import sys, statistics
sys.path.insert(0, __import__('os').environ.get('SWEEP', 'tools/sweep'))
sys.set_int_max_str_digits(0)
import engine
from maps._common import Stuck
from profile import orbit_samples

def vp(x, p):
    if x == 0: return 10**9
    x = abs(int(x)); n = 0
    while x % p == 0: x //= p; n += 1
    return n

def prec(s, t, p):
    best = 10**9
    for a, b in zip(s, t):
        if isinstance(a, (str, bool, tuple)) or a is None:
            if a != b: return -1
            continue
        best = min(best, vp(a - b, p))
    return best

def follow(m, s, k, p, K, j, T):
    t = list(s); t[k] = s[k] + j * p ** K; t = tuple(t)
    for i in range(1, T + 1):
        try:
            s2, la = m.step(s); t2, lb = m.step(t)
        except Stuck:
            return i - 1, None
        if la != lb or s2 is None or t2 is None:
            return i - 1, 'lab'
        s, t = s2, t2
        pr = prec(s, t, p)
        if pr <= 0:
            return i, 'p0'
        if pr >= 10**9:
            return i, 'merge'
    return T, prec(s, t, p)

def main(sl, K=60, T=300):
    for slug in sl:
        try:
            m = engine.load(slug)
            samp = orbit_samples(m, minbits=200)
        except Exception as e:
            print(slug[2:], 'ERROR', repr(e)[:80]); continue
        out = []
        for k in range(len(m.START)):
            for p in (2, 3):
                res = []
                for (_, s) in samp:
                    x = s[k]
                    if isinstance(x, (str, bool, tuple)) or int(x).bit_length() < 200: continue
                    for j in (1, 5):
                        res.append(follow(m, s, k, p, K, j, T))
                if not res: continue
                steps = statistics.median(r[0] for r in res)
                ends = {}
                for r in res:
                    e = r[1] if isinstance(r[1], str) or r[1] is None else 'T(prec%d)' % r[1]
                    ends[e] = ends.get(e, 0) + 1
                top = max(ends, key=ends.get)
                rate = K / steps if steps else float('inf')
                out.append(f"{m.VARS[k]}|p{p}: {steps:g} steps ({rate:.2f} digit/step) end={top}")
        print(slug[2:], f"[{getattr(m,'KIND','')}]", '; '.join(out), flush=True)

if __name__ == '__main__':
    main(sys.argv[1:] or engine.slugs())
