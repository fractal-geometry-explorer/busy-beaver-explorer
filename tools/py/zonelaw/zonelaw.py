#!/usr/bin/env python3
"""Generic zone-law fitter (lead 27 of leads-50-20261205): search a digit code and an affine number law p/q.

usage: zonelaw.py SNAPFILE [--side 0|1|both|all] [--last N] [--kmax 8] [--anywhere] [--top 5]

SNAPFILE is the output of tools/c/turnsnap.c (the tape at every record-alternation event, i.e. at each new visit to
an end).  --side 0 / 1 compares consecutive visits to the left / right end, --side all compares consecutive visits
whatever their side (half round trips).

Candidate codes (chosen from the last three tapes):
  * fixed width: two or three k-cell words (k = 2..kmax, among the 8 most frequent) read as digits 0, 1, (2), in every
    order;
  * run length: tokens 1^j 0 or 0^j 1, digit j (or j - min j), base = largest digit + 1.
The zone is the longest stretch that parses, with periodic stretches (period <= 6 digits, 3 or more periods) trimmed
off both ends; it must lie within --reach cells of the visited end unless --anywhere is given.  Each zone is a number
a with L digits (msd at the left, and separately msd at the right).  For consecutive zones (a, L) -> (b, L'):
  top:    q B^u x' - p x is within B^-d of an integer   (x = a / B^L, x' = b / B^L'; the law x' = (p/q B^-u) x + m)
  bottom: q b - p a B^t is divisible by B^d             (B-adic agreement of the low digits)
with 1 <= p, q <= 16, -3 <= u, t <= 3, d capped at 60.  A pair obeys the law if d >= 12 (random pairs: d of 1 to 3).
Ratios that are powers of B, and law shapes where the identity already holds for 30% of pairs (the compared digits
did not change), are dropped; codes whose zones are mostly periodic are skipped.

Check on the proved machine (busycoq SpaghettiS16FAR.v):
  gcc -O2 -o turnsnap tools/c/turnsnap.c   (raise W to 1<<23 for long runs)
  ./turnsnap 1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD 80000000 > s16.txt
  python3 tools/py/zonelaw/zonelaw.py s16.txt --kmax 4 --last 120
finds, at the right end, "0.98 of 119 pairs  bot  b = (1/3) a  code k4:0110|0111", which is 3b = a + m 2^L of
holdouts/1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD/py/div3.py, found blind (and, with --anywhere, the same law in
the code 0010|1010 at the left end).
"""
import re, sys, math, argparse, itertools
from collections import Counter
from fractions import Fraction


def load(fn):
    rows = []
    for line in open(fn):
        p = line.split()
        if len(p) < 6:
            continue
        t = p[5]
        h = t.index('[')
        rows.append((int(p[0]), int(p[1]), p[4], t.replace('[', '0'), h))
    return rows


def codes_for(sample, kmax):
    """candidate codes from a few sample tapes: list of (name, regex, tokmap)"""
    out = []
    for k in range(2, kmax + 1):
        cnt = Counter()
        for t in sample:
            for off in range(k):
                for i in range(off, len(t) - k + 1, k):
                    cnt[t[i:i + k]] += 1
        top = [w for w, _ in cnt.most_common(8) if w.strip('0')]
        for i in range(len(top)):
            for j in range(i + 1, len(top)):
                out.append((f"k{k}:{top[i]}|{top[j]}", [top[i], top[j]]))
        for i in range(len(top[:5])):
            for j in range(i + 1, len(top[:5])):
                for l in range(j + 1, len(top[:5])):
                    for perm in itertools.permutations([top[i], top[j], top[l]]):
                        out.append((f"k{k}:{'|'.join(perm)}", list(perm)))
    return out


def trim_periodic(ds, pmax=6, minrep=3):
    """drop a periodic prefix and suffix (period <= pmax, at least minrep periods)"""
    def plen(xs):
        best = 0
        for per in range(1, pmax + 1):
            n = per
            while n < len(xs) and xs[n] == xs[n - per]:
                n += 1
            if n >= minrep * per and n > best:
                best = n
        return best
    i = plen(ds)
    ds = ds[max(0, i - 2):] if i else ds
    j = plen(ds[::-1])
    ds = ds[:len(ds) - max(0, j - 2)] if j else ds
    return ds


def parse_fixed(t, toks, side, reach, anywhere):
    k = len(toks[0])
    d = {w: i for i, w in enumerate(toks)}
    rx = re.compile('(?:' + '|'.join(toks) + ')+')
    best = None
    for off in range(k):
        for m in rx.finditer(t, off):
            s, e = m.span()
            if e - s < 20 * k:
                continue
            if not anywhere:
                dist = s if side == 0 else len(t) - e
                if dist > reach:
                    continue
            digs = trim_periodic([d[t[i:i + k]] for i in range(s, e - k + 1, k)])
            if best is None or len(digs) > len(best[0]):
                best = (digs, s, e)
    return best


def parse_rl(t, one, side, reach, anywhere):
    a, b = ('1', '0') if one else ('0', '1')
    # tokens a^j b ; the zone is the whole tape between the outer separators
    s = t.find(b)
    e = t.rfind(b) + 1
    if s < 0 or e - s < 10:
        return None
    body = t[s + 1:e]
    digs = [len(x) for x in body.split(b)[:-1]] if body.endswith(b) else [len(x) for x in body.split(b)]
    return trim_periodic(digs), s, e


def agree_top(a, L, b, L2, B, p, q, u, cap):
    # q B^u b / B^L2 - p a / B^L near an integer
    if u >= 0:
        N = q * b * B ** (u + L) - p * a * B ** L2
    else:
        N = q * b * B ** L - p * a * B ** (L2 - u)
    D = B ** (L + L2 + max(0, -u))
    r = N % D
    dist = min(r, D - r)
    if dist == 0:
        return cap
    return min(cap, math.floor(math.log(D / dist, B)))


def agree_bot(a, b, B, p, q, t, cap):
    v = q * b - p * a * B ** t if t >= 0 else q * b * B ** (-t) - p * a
    if v == 0:
        return cap
    d = 0
    while v % B == 0 and d < cap:
        v //= B
        d += 1
    return d


def number(digs, B, msd_left, cap):
    ds = digs if msd_left else digs[::-1]
    # keep only the top cap digits for the top law and the bottom cap digits for the bottom law
    top = ds[:cap]
    bot = ds[-cap:]
    vt = 0
    for x in top:
        vt = vt * B + x
    vb = 0
    for x in bot:
        vb = vb * B + x
    return vt, len(top), vb, len(bot)


def is_power(fr, B):
    for k in range(-8, 9):
        if fr == Fraction(B) ** k:
            return True
    return False


def periodic(ds, pmax=12):
    for per in range(1, pmax + 1):
        if all(ds[i] == ds[i + per] for i in range(len(ds) - per)):
            return True
    return False


def score_code(zones, B, cap=60, need=12):
    """zones: list of digit lists (consecutive visits). returns best laws."""
    res = []
    live = [z for z in zones if len(z) >= 20]
    if sum(not periodic(z[:cap]) and not periodic(z[-cap:]) for z in live) < len(live) / 2:
        return res
    for msd_left in (True, False):
        nums = [number(z, B, msd_left, cap) for z in zones]
        pairs = [(nums[i], nums[i + 1]) for i in range(len(nums) - 1)
                 if nums[i][1] >= 20 and nums[i + 1][1] >= 20]
        if len(pairs) < 5:
            continue
        for p in range(1, 17):
            for q in range(1, 17):
                if math.gcd(p, q) != 1:
                    continue
                for u in range(-3, 4):
                    good = sum(1 for (x, y) in pairs
                               if agree_top(x[0], x[1], y[0], y[1], B, p, q, u, cap) >= need)
                    if good:
                        res.append((good / len(pairs), 'top', msd_left, Fraction(p, q) / Fraction(B) ** u, 0, 0, len(pairs)))
                    good = sum(1 for (x, y) in pairs
                               if agree_bot(x[2], y[2], B, p, q, u, cap) >= need)
                    if good:
                        res.append((good / len(pairs), 'bot', msd_left, Fraction(p, q) * Fraction(B) ** u, 0, 0, len(pairs)))
    static = {(r[1], r[2]) for r in res if r[3] == 1 and r[0] >= 0.3}
    res = [r for r in res if (r[1], r[2]) not in static and not is_power(r[3], B)]
    best = {}
    for r in res:
        key = (r[1], r[2], r[3])
        if key not in best or r[0] > best[key][0]:
            best[key] = r
    return sorted(best.values(), key=lambda r: -r[0])[:3]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('snap')
    ap.add_argument('--side', default='both', help='0, 1, both or all')
    ap.add_argument('--last', type=int, default=200)
    ap.add_argument('--kmax', type=int, default=8)
    ap.add_argument('--reach', type=int, default=40)
    ap.add_argument('--anywhere', action='store_true')
    ap.add_argument('--top', type=int, default=6)
    a = ap.parse_args()
    rows = load(a.snap)
    sides = [0, 1] if a.side == 'both' else ([-1] if a.side == 'all' else [int(a.side)])
    for side in sides:
        rs = [r for r in rows if r[1] == side or side == -1][-a.last:]
        sample = [r[3] for r in rs[-3:]]
        results = []
        for name, toks in codes_for(sample, a.kmax):
            zs = [parse_fixed(r[3], toks, side, a.reach, a.anywhere) for r in rs]
            zs = [z[0] if z else [] for z in zs]
            if sum(len(z) >= 20 for z in zs) < 6:
                continue
            for law in score_code(zs, len(toks)):
                results.append((law, name, sum(map(len, zs)) // len(zs)))
        for one in (True, False):
            zs = [parse_rl(r[3], one, side, a.reach, a.anywhere) for r in rs]
            zs = [z[0] if z else [] for z in zs]
            mx = max((max(z) for z in zs if z), default=0)
            mn = min((min(z) for z in zs if z), default=0)
            if mx == 0 or mx - mn > 40:
                continue
            for shift in sorted({0, mn}):
                zz = [[x - shift for x in z] for z in zs]
                for law in score_code(zz, mx - shift + 1):
                    results.append((law, f"rl:{'1^j0' if one else '0^j1'} digit=j-{shift} B={mx - shift + 1}", sum(map(len, zs)) // len(zs)))
        results.sort(key=lambda x: -x[0][0])
        print(f"side {side}: {len(rs)} visits")
        for law, name, avg in results[:a.top]:
            fr, kind, ml, ratio, _, _, n = law
            what = f"x' = ({ratio}) x + m (mod 1)" if kind == 'top' else f"b = ({ratio}) a  (B-adically)"
            print(f"  {fr:5.2f} of {n} pairs  {kind:3s} msd={'L' if ml else 'R'}  {what}  code {name}  avg zone {avg} digits")


if __name__ == '__main__':
    main()
