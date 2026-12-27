"""Defect count of a tape snapshot: how many pieces the periodic background ("sea") is cut into.

usage: gcc -O2 -o tools/seas/turnsat tools/seas/turnsat.c
       tools/seas/turnsat MACHINE 10500000000 1000000 ... 10000000000 > M.snap
       python3 tools/seas/defects.py M.snap [M2.snap ...]          (one JSON line per file)

Each cell is given to the periodic stretch of shortest period p <= 24 that covers it (stretch length at least
max(4p, 16), as in seasig.py). A *domain* is a maximal run of cells given to one stretch; its word is the primitive
period rotated to its least rotation. The *sea words* of a machine are the words that cover at least 5% of the tape
in any of its last three snapshots. A *defect* is the gap between two consecutive sea domains: it may be empty
(a phase slip, or a change of sea word) or hold irregular cells and domains of other words.
"""
import collections
import json
import math
import sys

import numpy as np

MAXP = 24


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def primitive(w):
    n = len(w)
    return not any(n % p == 0 and w[:p] * (n // p) == w for p in range(1, n))


def domains(t):
    """List of (start, end, word) with end exclusive, word None for irregular cells, covering the tape in order."""
    a = np.frombuffer(t.encode(), dtype=np.uint8)
    n = len(a)
    owner = np.full(n, -1, dtype=np.int64)
    words = []
    for p in range(1, MAXP + 1):
        if n <= p:
            break
        eq = np.concatenate(([0], (a[:-p] == a[p:]).astype(np.int8), [0]))
        d = np.diff(eq)
        starts = np.flatnonzero(d == 1)
        ends = np.flatnonzero(d == -1)
        keep = (ends - starts + p) >= max(4 * p, 16)
        for i, j in zip(starts[keep], ends[keep]):
            w = t[i:i + p]
            if not primitive(w):
                continue
            seg = owner[i:j + p]
            seg[seg == -1] = len(words)
            words.append(canon(w))
    cut = np.flatnonzero(np.diff(owner) != 0) + 1
    bounds = np.concatenate(([0], cut, [n]))
    return [(int(s), int(e), words[owner[s]] if owner[s] >= 0 else None) for s, e in zip(bounds[:-1], bounds[1:])]


def read(path):
    snaps = []
    note = None
    for line in open(path):
        p = line.split()
        if p and p[0] in ("S", "R", "L") and len(p) == 6:
            snaps.append((p[0], int(p[1]), p[5]))
        elif p:
            note = " ".join(p)
    return snaps, note


def measure(doms, sea):
    n = doms[-1][1]
    seadoms = [(s, e) for s, e, w in doms if w in sea]
    cover = sum(e - s for s, e in seadoms)
    irregular = sum(e - s for s, e, w in doms if w is None)
    gaps = [b[0] - a[1] for a, b in zip(seadoms, seadoms[1:])]
    return {"len": n, "sea": round(cover / n, 4), "irregular": round(irregular / n, 4), "defects": len(gaps),
            "slips": sum(g == 0 for g in gaps), "widest": max(gaps, default=0),
            "longest_domain": max((e - s for s, e in seadoms), default=0)}


def slope(xs, ys):
    pts = [(math.log(x), math.log(y)) for x, y in zip(xs, ys) if y > 0]
    if len(pts) < 2:
        return None
    mx = sum(x for x, _ in pts) / len(pts)
    my = sum(y for _, y in pts) / len(pts)
    den = sum((x - mx) ** 2 for x, _ in pts)
    return round(sum((x - mx) * (y - my) for x, y in pts) / den, 2) if den else None


def analyse(path):
    snaps, note = read(path)
    doms = [domains(t) for _, _, t in snaps]
    cov = collections.Counter()
    last_step = max((s for k, s, _ in snaps if k == "S"), default=0)
    for (kind, step, t), ds in zip(snaps, doms):
        if step >= last_step:
            for s, e, w in ds:
                if w is not None and (e - s) / len(t) >= 0:
                    cov[(kind, w)] += (e - s) / len(t)
    sea = sorted({w for (k, w), v in cov.items() if v >= 0.05})
    rows = [dict(side=k, step=s, **measure(ds, sea)) for (k, s, _), ds in zip(snaps, doms)]
    fit = [r for r in rows if r["side"] == "S" and r["step"] >= 10 ** 8]
    return {"sea_words": sea, "note": note, "rows": rows,
            "defect_exponent": slope([r["step"] for r in fit], [r["defects"] for r in fit]),
            "length_exponent": slope([r["step"] for r in fit], [r["len"] for r in fit])}


if __name__ == "__main__":
    for path in sys.argv[1:]:
        name = path.split("/")[-1].removesuffix(".snap")
        print(json.dumps({"machine": name, **analyse(path)}))
