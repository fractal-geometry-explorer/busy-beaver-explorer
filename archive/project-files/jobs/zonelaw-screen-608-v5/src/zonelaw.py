"""zonelaw: look for arithmetic laws in the binary zones of a machine's tape.

usage (from the repository root):
  gcc -O2 -o /tmp/zsnap tools/zonelaw/zsnap.c
  python3 tools/zonelaw/zonelaw.py MACHINE [STEPS]              one machine, prints a report
  python3 tools/zonelaw/zonelaw.py --list FILE [STEPS] [JOBS]   every machine in FILE, writes JSON lines to stdout

What it does. zsnap records the tape at the ends of sweeps (R = visits to the right end, L = visits to the left end).
In each snapshot the script looks for a long stretch of the tape that is a word over a few frequent tokens: two w-cell
tokens (w = 1..6), two tokens of different widths (a variable-length code such as 10/110), or three w-cell tokens
(base 3). It reads the stretch as a number in base 2 or 3 (below "2^L" means base^L; for two tokens which one is 0
does not matter, see below), and asks whether the numbers of consecutive snapshots obey an affine law with small
coefficients. Two kinds of law are tested, each with the most significant digit at either end:

  F (high end, fractions):  x = a / 2^L, x' = b / 2^L'  and  q x' = p x + m  for small integers p, q and m in Z/12.
                            Checked to 2^-(min(L, L') - 6), so the last few low digits may differ.
                            Example: 1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD, where 6 x' = x + m, m in {2, 3, 4}
                            (3 b = a + m 2^L in the notation of that machine's py/div3.py).
  Z (low end, 2-adic):      q b = p a + c  (mod 2^K) for small integers p, q, c, with K = min(L, L') - 6 (at most 60).
                            The top digits may differ (carries, junk next to the zone).

Swapping which token means 0 replaces x by 1 - x (or b by -1 - b mod 2^K), which keeps p and q and only changes m (or
c), so one assignment suffices (for three tokens the script tries the 3 orders not related by d -> 2 - d). A pair of
snapshots only counts for F if the top 12 digits changed, and for Z if the bottom 12 digits changed (otherwise any law
with p/q near 1 fits). A law is reported when one coprime pair (p, q) fits at least 30% of at least 10 consecutive
pairs with at most 4 different constants, and at most 4 pairs (p, q) fit that sequence (more means the digits at that
end hardly vary).

Kinds: p = q is a counter (the zone changes by a constant); p/q = +-2^k only shifts the digits (the zone moved or
lost digits at one end); every other p/q is a "scale" law, where the round trip multiplies the number by p/q.
A law is "periodic" instead when the digits at its end repeat every 2 to 4 visits (for at least half of the visits):
then it describes a toggle, not arithmetic.  Scale
laws are the candidates for a computed-automaton (FAR) proof.  This is a screen, not a proof.
"""
import json
import math
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor

import numpy as np

ZSNAP = os.environ.get("ZSNAP", "/tmp/zsnap")
MINL = 24          # fewest digits in a zone
SLACK = 6          # low (F) or high (Z) digits allowed to differ
PQ = 16            # largest |p|, q
KINDS = ["scale", "counter", "shift", "periodic", "static"]
MDEN = 12          # F laws allow m with denominator dividing 12
CMAX = 16          # largest |c| for Z laws
MINPAIRS = 10
MAXCONSTS = 4       # a law may use at most this many different constants m (or c)
MINFRAC = 0.3
MAXLAWS = 4         # more passing (p, q) than this for one sequence: degenerate, ignored

PS = np.array([p for p in range(-PQ, PQ + 1) for q in range(1, PQ + 1) if p and math.gcd(p, q) == 1], dtype=np.int64)
QS = np.array([q for p in range(-PQ, PQ + 1) for q in range(1, PQ + 1) if p and math.gcd(p, q) == 1], dtype=np.int64)


PSu = PS.astype(np.uint64)
QSu = QS.astype(np.uint64)


def snapshots(machine, steps):
    out = subprocess.run([ZSNAP, machine, str(steps)], capture_output=True, text=True, check=True).stdout
    ev = []
    for line in out.splitlines():
        f = line.split()
        if f[0] == "HALT":
            return None, int(f[1])
        if f[0] in "RL" and len(f) == 5:
            ev.append((f[0], int(f[1]), f[2], f[4]))
    return ev, None


def candidates(ev):
    """Token tuples that cover a long stretch of the last snapshots.  The digit of a token is its index in the tuple.

    Three families: two tokens of the same width w = 1..6 (base 2), two tokens of different widths up to 5 (base 2,
    a variable-length code), and three tokens of the same width 2..5 (base 3, in each of the 3 digit orders that are
    not related by d -> 2 - d)."""
    found = {}
    lasts = [e[3] for e in [e for e in ev if e[0] == "R"][-3:] + [e for e in ev if e[0] == "L"][-3:]]
    for s in lasts:
        tops = {w: [g for g, _ in Counter(s[i:i + w] for i in range(0, len(s) - w + 1)).most_common(12)]
                for w in range(1, 7)}
        tries = []
        for w in range(1, 7):
            t = tops[w]
            tries += [("2", tuple(sorted((t[i], t[j])))) for i in range(len(t)) for j in range(i + 1, len(t))]
        for w1 in range(1, 6):
            for w2 in range(w1 + 1, 6):
                tries += [("2v", (u, v)) for u in tops[w1][:4] for v in tops[w2][:4]]
        for w in range(2, 6):
            t = tops[w][:8]
            tries += [("3", tuple(sorted((t[i], t[j], t[k])))) for i in range(len(t)) for j in range(i + 1, len(t))
                      for k in range(j + 1, len(t))]
        for fam, toks in tries:
            if (fam, toks) in found:
                continue
            z = zone(s, toks)
            found[(fam, toks)] = len(z) * len(toks[0]) if len(z) >= MINL else 0
    keep = []
    for fam, n in (("2", 10), ("2v", 3), ("3", 3)):
        best = sorted(((sc, t) for (f, t), sc in found.items() if f == fam and sc > 0), reverse=True)[:n]
        for sc, t in best:
            if fam == "3":
                keep += [t, (t[1], t[0], t[2]), (t[0], t[2], t[1])]
            else:
                keep.append(t)
    return keep


_rx = {}


def zone(s, toks):
    """Digits (token i -> digit i) of the longest run of tokens in s in which every token is at least 5% (10% for
    two tokens)."""
    if len(toks) == 2 and len(toks[0]) == len(toks[1]):
        return zone2(s, *toks)
    if toks not in _rx:
        alt = "|".join(sorted(toks, key=len, reverse=True))
        _rx[toks] = (re.compile("(?:%s){%d,}" % (alt, MINL)), re.compile(alt), {t: str(i) for i, t in enumerate(toks)})
    rx, one, val = _rx[toks]
    best = ""
    share = 0.1 if len(toks) == 2 else 0.05
    for m in rx.finditer(s):
        seg = m.group(0)
        if len(seg) // len(toks[-1]) <= len(best):
            continue
        d = "".join(val[t] for t in one.findall(seg))
        if len(d) > len(best) and all(d.count(str(i)) >= share * len(d) for i in range(len(toks))):
            best = d
    return best


def zone2(s, u, v):
    """Digits (u -> 0, v -> 1) of the longest run of u/v tokens in s that uses both tokens (each at least 10%)."""
    w = len(u)
    if w == 1:                                   # raw bits: the tape from its first 1 to its last 1
        d = s.strip("0")
        if u == "1":
            d = d.translate(_FLIP)
        return d if len(d) >= MINL else ""
    key = (u, v)
    if key not in _rx:
        i = next(i for i in range(w) if u[i] != v[i])
        _rx[key] = (re.compile("(?:%s|%s){%d,}" % (u, v, MINL)), i, str.maketrans(u[i] + v[i], "01"))
    rx, i, tr = _rx[key]
    best = ""
    for m in rx.finditer(s):
        if (m.end() - m.start()) // w > len(best):
            d = m.group(0)[i::w].translate(tr)
            n1 = d.count("1")
            if 0.1 * len(d) <= n1 <= 0.9 * len(d):
                best = d
    return best


_FLIP = str.maketrans("01", "10")


def test_pair(a_digits, b_digits, base=2):
    """Return ({(p, q): m} for F laws, {(p, q): c} for Z laws) for one pair of digit strings (most significant first)."""
    lo = min(len(a_digits), len(b_digits))
    fl, zl = {}, {}
    lb = math.log2(base)
    K = int(60 / lb)                               # digits that fit in about 60 bits
    # F: the top K digits as integers over the common denominator base^K
    toldig = min(lo - SLACK, K - int(10 / lb))
    if toldig * lb >= 18 and a_digits[:12] != b_digits[:12]:
        D = base ** K
        A = int(a_digits[:K].ljust(K, "0"), base)
        B = int(b_digits[:K].ljust(K, "0"), base)
        r = (QS * (B / D) - PS * (A / D)) * MDEN       # m = k / MDEN
        m = np.rint(r)
        ok = np.abs(r - m) < MDEN * (np.abs(PS) + QS + 1) * float(base) ** -toldig
        for idx in np.nonzero(ok)[0]:
            p, q, k = int(PS[idx]), int(QS[idx]), int(m[idx])
            d = MDEN * (q * B - p * A) - k * D             # exact check on the top K digits
            if abs(d) <= MDEN * (abs(p) + q) * base ** (K - toldig):
                g = math.gcd(k, MDEN)
                fl[(p, q)] = str(k // g) if g == MDEN else "%d/%d" % (k // g, MDEN // g)
    # Z: the low Kz digits, mod base^Kz
    Kz = min(lo - SLACK, K)
    if Kz * lb >= 30 and a_digits[-12:] != b_digits[-12:]:
        if base == 2:
            mask = np.uint64((1 << Kz) - 1)
            a = np.uint64(int(a_digits[-Kz:], 2))
            b = np.uint64(int(b_digits[-Kz:], 2))
            with np.errstate(over="ignore"):
                c = (QSu * b - PSu * a) & mask             # wraps mod 2^64, exact mod 2^Kz
            cf = c.astype(np.float64)
            hits = np.nonzero((cf <= CMAX) | (cf >= float((1 << Kz) - CMAX - 1)))[0]
            vals = [int(c[i]) for i in hits]
        else:
            M = base ** Kz
            a, b = int(a_digits[-Kz:], base), int(b_digits[-Kz:], base)
            vals, hits = [], []
            for i in range(len(PS)):
                cc = (int(QS[i]) * b - int(PS[i]) * a) % M
                if cc <= CMAX or cc >= M - CMAX:
                    vals.append(cc)
                    hits.append(i)
        M = base ** Kz
        for i, cc in zip(hits, vals):
            if cc > M // 2:
                cc -= M
            if abs(cc) <= CMAX:
                zl[(int(PS[i]), int(QS[i]))] = cc
    return fl, zl


def is_power(n, base):
    while n % base == 0:
        n //= base
    return n == 1


def analyse(machine, steps=200_000_000):
    ev, halt = snapshots(machine, steps)
    if ev is None:
        return {"machine": machine, "halt": halt}
    res = {"machine": machine, "events": len(ev), "laws": []}
    if len(ev) < 2 * MINPAIRS:
        return res
    cands = candidates(ev)
    res["tokens"] = ["/".join(c) for c in cands]
    for toks in cands:
        base = len(toks)
        allz = [zone(e[3], toks) for e in ev]
        seqs = {"R": [z for e, z in zip(ev, allz) if e[0] == "R"], "L": [z for e, z in zip(ev, allz) if e[0] == "L"],
                "RL": allz}
        for sname, zs in seqs.items():
            for lag in (1, 2):
                for orient in ("msb-left", "msb-right"):
                    tally = defaultdict(list)
                    n = 0
                    # a form is degenerate when its end of the zone hardly changes (e.g. a periodic block on top)
                    rd = [z[::-1] if orient == "msb-right" else z for z in zs if len(z) >= MINL]
                    live = {"F": len({z[:24] for z in rd}) >= 0.25 * len(rd),
                            "Z": len({z[-24:] for z in rd}) >= 0.25 * len(rd)}
                    # an end whose digits repeat with period 2..4 visits (a toggle, not a counter)
                    periodic = {f: any(sum(e(rd[i]) == e(rd[i + P]) for i in range(len(rd) - P)) >= 0.5 * (len(rd) - P)
                                       for P in (2, 3, 4)) if len(rd) > 8 else False
                                for f, e in (("F", lambda z: z[:24]), ("Z", lambda z: z[-24:]))}
                    for i in range(len(zs) - lag):
                        a, b = zs[i], zs[i + lag]
                        if len(a) < MINL or len(b) < MINL:
                            continue
                        if orient == "msb-right":
                            a, b = a[::-1], b[::-1]
                        n += 1
                        fl, zl = test_pair(a, b, base)
                        for pq, mm in (fl.items() if live["F"] else ()):
                            tally[("F",) + pq].append((mm, len(b) - len(a)))
                        for pq, c in (zl.items() if live["Z"] else ()):
                            tally[("Z",) + pq].append((c, len(b) - len(a)))
                    if n < MINPAIRS:
                        continue
                    passing = [k for k, hits in tally.items() if len(hits) >= MINPAIRS and len(hits) >= MINFRAC * n]
                    nform = Counter(k[0] for k in passing)
                    for (form, p, q), hits in tally.items():
                        # many different (p, q) fitting the same pairs means the digits at that end hardly vary
                        if (form, p, q) in passing and nform[form] <= MAXLAWS and \
                                len({h[0] for h in hits}) <= MAXCONSTS:
                            consts = Counter(h[0] for h in hits)
                            growth = Counter(h[1] for h in hits)
                            kind = ("periodic" if periodic[form] else
                                    "static" if p == q and set(consts) == {0} else
                                    "counter" if p == q else "shift" if is_power(abs(p), base) and is_power(q, base) else "scale")
                            res["laws"].append({
                                "tokens": "/".join(toks), "base": base, "visits": sname, "lag": lag, "msb": orient,
                                "form": form, "p": p, "q": q, "kind": kind, "fit": len(hits), "pairs": n,
                                "consts": dict(sorted(consts.items())[:12]),
                                "growth": dict(sorted(growth.items())[:8]),
                                "zone_len": len(zs[-1]),
                            })
    best = {}
    for r in res["laws"]:
        key = (r["visits"], r["lag"], r["msb"], r["form"], r["p"], r["q"])
        if key not in best or r["fit"] > best[key]["fit"]:
            best[key] = r
    lag1 = {(k[0], k[2], k[3]) for k in best if k[1] == 1}
    res["laws"] = [r for k, r in best.items() if k[1] == 1 or (k[0], k[2], k[3]) not in lag1]
    res["laws"].sort(key=lambda r: (KINDS.index(r["kind"]) if r["kind"] in KINDS else 9, -r["fit"] / r["pairs"], -r["fit"]))
    return res


def summary(res):
    lines = [res["machine"]]
    if "halt" in res:
        return lines[0] + ": halts at step %d" % res["halt"]
    lines.append("  %d snapshots; token pairs tried: %s" % (res["events"], ", ".join(res.get("tokens", []))))
    if not res["laws"]:
        lines.append("  no law found")
    for r in res["laws"][:15]:
        lines.append("  %-6s %-4s lag %d %-9s %s: %d x' = %d x + const  [%s]  fit %d/%d  consts %s  growth %s  L=%d" % (
            r["tokens"], r["visits"], r["lag"], r["msb"], r["form"], r["q"], r["p"], r["kind"], r["fit"], r["pairs"],
            r["consts"], r["growth"], r["zone_len"]))
    return "\n".join(lines)


def _job(args):
    m, steps = args
    try:
        return analyse(m, steps)
    except Exception as e:  # keep the batch going
        return {"machine": m, "error": repr(e)}


def main():
    if sys.argv[1] == "--list":
        ms = [l.split()[-1] for l in open(sys.argv[2]) if l.strip()]
        steps = int(float(sys.argv[3])) if len(sys.argv) > 3 else 200_000_000
        jobs = int(sys.argv[4]) if len(sys.argv) > 4 else os.cpu_count()
        with ProcessPoolExecutor(jobs) as ex:
            for r in ex.map(_job, [(m, steps) for m in ms]):
                print(json.dumps(r), flush=True)
    else:
        steps = int(float(sys.argv[2])) if len(sys.argv) > 2 else 200_000_000
        print(summary(analyse(sys.argv[1], steps)))


if __name__ == "__main__":
    main()
