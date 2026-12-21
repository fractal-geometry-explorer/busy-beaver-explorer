#!/usr/bin/env python3
"""Driver for scan.c: exhaustive or windowed scans over C, exact re-checks, and a JSONL record of every hit.

  python3 search.py window --n 5 --k 20 --s 10 [--anchor 1]
  python3 search.py run --n 5 --k 8-22 [--s all|lo-hi] [--anchor 1] [--max-window 2e8] [--jobs 4] --out results/x.jsonl

"run" scans, for every (k, s), the complete window of C values that can possibly realize a permutation (see
window_for), unless it is wider than --max-window, in which case it scans the --max-window values of C of smallest
absolute value inside it and marks the record "partial". Each hit is re-checked with ladder.realized (exact
integers) before it is written. One summary line per (k, s) records the window, whether it was complete, the
number of C tried, the prefix histogram from scan.c and the number of hits.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from ladder import Encoding, realized  # noqa: E402

SCAN = Path(os.environ.get("FEWSLOT_SCAN", "/tmp/fewslot-scan"))


def build_scan() -> Path:
    src = HERE / "scan.c"
    if not SCAN.exists() or SCAN.stat().st_mtime < src.stat().st_mtime:
        subprocess.run(["gcc", "-O3", "-march=native", "-o", str(SCAN), str(src)], check=True)
    return SCAN


def window_for(enc: Encoding, k: int, s: int, to: Encoding | None = None) -> tuple[int, int] | None:
    """Every C realizing a permutation lies in the returned closed interval (or there is none).

    Take the slot j* of largest exponent. Some slot i maps to it, with u = s + a_j* - a_i odd steps, and
    3^{a_j*} C = 2^k b_j* - 3^u b_i - G with 3^u - 2^u <= G <= 2^{k-u} (3^u - 2^u) (odd steps as early / as late as
    possible). The union over i of these intervals is returned as one hull.
    """
    to = to or enc
    jstar = max(range(to.n), key=lambda j: to.a[j])
    aj = to.a[jstar]
    lo = hi = None
    for i in range(enc.n):
        u = s + aj - enc.a[i]
        if u < 0 or u > k:
            continue
        gmin = 3 ** u - 2 ** u
        gmax = 2 ** (k - u) * (3 ** u - 2 ** u)
        top = (2 ** k) * to.b[jstar] - 3 ** u * enc.b[i] - gmin
        bot = (2 ** k) * to.b[jstar] - 3 ** u * enc.b[i] - gmax
        d = 3 ** aj
        l, h = -((-bot) // d), top // d  # ceil, floor
        if l > h:
            continue
        lo = l if lo is None else min(lo, l)
        hi = h if hi is None else max(hi, h)
    if lo is None:
        return None
    return lo, hi


def smallest_abs(lo: int, hi: int, m: int) -> list[tuple[int, int]]:
    """Sub-intervals of [lo, hi] holding the m values of smallest |C|."""
    if hi - lo + 1 <= m:
        return [(lo, hi)]
    if lo >= 0:
        return [(lo, lo + m - 1)]
    if hi <= 0:
        return [(hi - m + 1, hi)]
    half = m // 2
    a, b = max(lo, -half), min(hi, m - half - 1)
    # rebalance if one side was clipped
    short = m - (b - a + 1)
    if short > 0:
        if a == lo:
            b = min(hi, b + short)
        else:
            a = max(lo, a - short)
    return [(a, b)]


def split(lo: int, hi: int, parts: int) -> list[tuple[int, int]]:
    total = hi - lo + 1
    step = -(-total // parts)
    out = []
    x = lo
    while x <= hi:
        out.append((x, min(hi, x + step - 1)))
        x += step
    return out


def run_scan(enc: Encoding, k: int, s: int, lo: int, hi: int,
             to: Encoding | None = None) -> tuple[list[tuple[int, list[int]]], list[int], int]:
    cmd = [str(SCAN), str(enc.n), str(k), str(s), str(lo), str(hi),
           "-b", ",".join(map(str, enc.b)), "-a", ",".join(map(str, enc.a))]
    if to is not None:
        cmd += ["-B", ",".join(map(str, to.b)), "-A", ",".join(map(str, to.a))]
    out = subprocess.run(cmd, check=True, capture_output=True, text=True).stdout
    hits, hist, count = [], [], 0
    for line in out.splitlines():
        p = line.split()
        if p[0] == "HIT":
            hits.append((int(p[1]), [int(v) for v in p[2:]]))
        elif p[0] == "HIST":
            hist = [int(v) for v in p[1:]]
        elif p[0] == "COUNT":
            count = int(p[1])
    return hits, hist, count


def parse_range(text: str) -> list[int]:
    if "-" in text:
        a, b = text.split("-")
        return list(range(int(a), int(b) + 1))
    return [int(v) for v in text.split(",")]


def cmd_window(args):
    enc = make_enc(args)
    w = window_for(enc, args.k, args.s, make_to(args, enc))
    print(w, None if w is None else w[1] - w[0] + 1)


def make_enc(args) -> Encoding:
    if args.offsets:
        b = tuple(int(v) for v in args.offsets.split(","))
    else:
        b = tuple([args.anchor] * args.n)
    a = tuple(int(v) for v in args.exps.split(",")) if args.exps else tuple(range(args.n))
    return Encoding(b, a)


def make_to(args, enc: Encoding) -> Encoding | None:
    if not (args.to_offsets or args.to_exps):
        return None
    b = tuple(int(v) for v in args.to_offsets.split(",")) if args.to_offsets else enc.b
    a = tuple(int(v) for v in args.to_exps.split(",")) if args.to_exps else enc.a
    return Encoding(b, a)


def cmd_run(args):
    build_scan()
    enc = make_enc(args)
    to = make_to(args, enc)
    extra = {} if to is None else {"B": to.b, "A": to.a}
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    ks = parse_range(args.k)
    maxw = int(float(args.max_window))
    with out.open("a") as fh, ThreadPoolExecutor(args.jobs) as pool:
        for k in ks:
            if args.s == "all":
                ss = range(0, k + 1)
            elif args.s.startswith("band"):
                band = int(args.s[4:])
                ss = range(max(0, k // 2 - band), min(k, k // 2 + band) + 1)
            else:
                ss = parse_range(args.s)
            for s in ss:
                w = window_for(enc, k, s, to)
                if w is None:
                    continue
                lo, hi = w
                width = hi - lo + 1
                complete = width <= maxw
                pieces = [(lo, hi)] if complete else smallest_abs(lo, hi, maxw)
                jobs = [p for (a, b) in pieces for p in split(a, b, args.jobs)]
                res = list(pool.map(lambda ab: run_scan(enc, k, s, ab[0], ab[1], to), jobs))
                hist = [0] * (enc.n + 1)
                count = 0
                nh = 0
                for hits, h, c in res:
                    count += c
                    hist = [x + y for x, y in zip(hist, h)]
                    for C, g in hits:
                        g2 = realized(enc, k, s, C, to)
                        if g2 != g:
                            raise SystemExit(f"exact check failed: k={k} s={s} C={C} scan={g} exact={g2}")
                        fh.write(json.dumps({"type": "hit", "n": enc.n, "b": enc.b, "a": enc.a,
                                             "k": k, "s": s, "C": C, "g": g, **extra}) + "\n")
                        nh += 1
                fh.write(json.dumps({"type": "scan", "n": enc.n, "b": enc.b, "a": enc.a, "k": k, "s": s,
                                     "window": [lo, hi], "complete": complete,
                                     "scanned": [list(p) for p in pieces], "count": count,
                                     "hist": hist, "hits": nh, **extra}) + "\n")
                fh.flush()
                print(f"k={k} s={s} window={width:.3g} {'complete' if complete else 'partial'} "
                      f"count={count} hits={nh}", flush=True)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("window", "run"):
        p = sub.add_parser(name)
        p.add_argument("--n", type=int, required=True)
        p.add_argument("--anchor", type=int, default=1)
        p.add_argument("--offsets", default="", help="comma list b_i (overrides --anchor)")
        p.add_argument("--exps", default="", help="comma list a_i (default 0..n-1)")
        p.add_argument("--to-offsets", default="", help="target offsets B_j, for blocks between two slot forms")
        p.add_argument("--to-exps", default="", help="target exponents A_j")
        if name == "window":
            p.add_argument("--k", type=int, required=True)
            p.add_argument("--s", type=int, required=True)
        else:
            p.add_argument("--k", required=True)
            p.add_argument("--s", default="all", help="all, lo-hi, a,b,c, or bandW for k//2-W..k//2+W")
            p.add_argument("--max-window", default="2e8")
            p.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
            p.add_argument("--out", required=True)
    args = ap.parse_args()
    {"window": cmd_window, "run": cmd_run}[args.cmd](args)


if __name__ == "__main__":
    main()
