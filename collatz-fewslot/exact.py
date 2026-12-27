#!/usr/bin/env python3
"""Complete block lists by residue (rscan.c), for exact minima and lower bounds.

  python3 exact.py run --n 5 --k 1-30 [--offsets 1,1,1,2,2] [--exps ..] [--to-offsets ..] [--to-exps ..]
                       [--jobs 4] --out results/exact/w5_c1.jsonl
  python3 exact.py table results/exact/*.jsonl [--json out.json]     (the measures of widths.py, with full offsets)
  python3 exact.py selftest

Why this is complete. A block (k, s, C) is determined by its residue r = 3^{-s} C mod 2^k, 0 <= r < 2^k
(ladder.block_r_beta), and conversely r determines the block: s and beta are read off the k-step trajectories of
x_i = b_i + 3^{a_i} r, and C = 3^s r - 2^k beta. So trying the 2^k residues finds every block of length k, for
every s and every permutation at once. search.py instead walks a window of C values for each (k, s), about
(3/2)^k times as many candidates in total.

Output: the JSONL format of search.py, so analyze.py, widths.py and compile.py read it unchanged. One "scan" line
per (k, s) with "complete": true and "method": "residues", and one "hit" line per (k, s, g) carrying the C of
smallest absolute value and "count", the number of blocks with that (k, s, g). Every block that rscan.c reports is
re-checked with ladder.realized (exact integers) before it is counted. Runs append and skip the k already present.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from ladder import Encoding, realized, run  # noqa: E402

RSCAN = Path(os.environ.get("FEWSLOT_RSCAN", "/tmp/fewslot-rscan"))


def build() -> Path:
    src = HERE / "rscan.c"
    if not RSCAN.exists() or RSCAN.stat().st_mtime < src.stat().st_mtime:
        subprocess.run(["gcc", "-O3", "-march=native", "-o", str(RSCAN), str(src)], check=True)
    return RSCAN


def block_from_r(enc: Encoding, to: Encoding, k: int, r: int):
    """(s, C, g) of the block with residue r, or None. Exact integers; independent of rscan.c."""
    ys, es = [], []
    for i in range(enc.n):
        y, u, _ = run(enc.b[i] + 3 ** enc.a[i] * r, k)
        ys.append(y)
        es.append(enc.a[i] + u)
    s = min(es) - min(to.a)
    idx = {a: j for j, a in enumerate(to.a)}
    g = [idx.get(e - s) for e in es]
    if s < 0 or None in g or len(set(g)) != enc.n:
        return None
    num = ys[0] - to.b[g[0]]
    if num % 3 ** to.a[g[0]]:
        return None
    beta = num // 3 ** to.a[g[0]]
    if any(ys[i] != to.b[g[i]] + 3 ** to.a[g[i]] * beta for i in range(enc.n)):
        return None
    return s, 3 ** s * r - (1 << k) * beta, g


def scan_k(enc: Encoding, to: Encoding, k: int, jobs: int = 4, parts: int | None = None):
    """All blocks of length k as a list of (s, C, g), each confirmed by ladder.realized."""
    exe = build()
    total = 1 << k
    low = k % 16 or 16  # rscan.c splits the work by the lowest chunk of r
    if parts is None:
        parts = min(1 << low, max(1, total >> 26))
    base = [str(exe), str(enc.n), str(k), "-b", ",".join(map(str, enc.b)), "-a", ",".join(map(str, enc.a)),
            "-B", ",".join(map(str, to.b)), "-A", ",".join(map(str, to.a))]

    def one(p):
        out = subprocess.run(base + ["-p", str(p), str(parts)], check=True,
                             capture_output=True, text=True).stdout.split("\n")
        done = [l for l in out if l.startswith("D ")]
        assert len(done) == 1 and done[0].split()[2:4] == [str(p), str(parts)], out[-3:]
        return [l for l in out if l.startswith("H ")], int(done[0].split()[4])

    blocks, tried = [], 0
    with ThreadPoolExecutor(jobs) as ex:
        for lines, t in ex.map(one, range(parts)):
            tried += t
            for l in lines:
                _, kk, s, r, g = l.split()
                s, r, g = int(s), int(r), [int(v) for v in g.split(",")]
                got = block_from_r(enc, to, k, r)
                assert got is not None and got[0] == s and got[2] == g, (k, r, got)
                C = got[1]
                assert realized(enc, k, s, C, to) == g, (k, s, C)
                blocks.append((s, C, g))
    assert tried == total
    return blocks


def records(enc: Encoding, to: Encoding, two_forms: bool, k: int, blocks):
    head = {"n": enc.n, "b": list(enc.b), "a": list(enc.a)}
    if two_forms:
        head.update({"B": list(to.b), "A": list(to.a)})
    best: dict = {}
    count: dict = defaultdict(int)
    for s, C, g in blocks:
        key = (s, tuple(g))
        count[key] += 1
        if key not in best or (abs(C), C) < (abs(best[key]), best[key]):
            best[key] = C
    per_s = defaultdict(int)
    for (s, g) in best:
        per_s[s] += count[(s, g)]
    out = []
    for s in range(k + 1):
        out.append({"type": "scan", **head, "k": k, "s": s, "complete": True, "method": "residues",
                    "count": 1 << k, "hits": per_s[s]})
    for (s, g), C in sorted(best.items()):
        out.append({"type": "hit", **head, "k": k, "s": s, "C": C, "g": list(g), "count": count[(s, g)]})
    return out


def parse_range(t: str) -> list[int]:
    lo, _, hi = t.partition("-")
    return list(range(int(lo), int(hi or lo) + 1))


def ints(t):
    return tuple(int(v) for v in t.split(","))


def cmd_run(args):
    n = args.n
    enc = Encoding(ints(args.offsets) if args.offsets else tuple([args.anchor] * n),
                   ints(args.exps) if args.exps else tuple(range(n)))
    two = bool(args.to_offsets or args.to_exps)
    to = Encoding(ints(args.to_offsets) if args.to_offsets else enc.b,
                  ints(args.to_exps) if args.to_exps else enc.a) if two else enc
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    have = set()
    if out.exists():
        for line in open(out):
            d = json.loads(line)
            if d["type"] == "scan" and d["s"] == d["k"]:
                have.add(d["k"])
    for k in parse_range(args.k):
        if k in have:
            continue
        blocks = scan_k(enc, to, k, args.jobs)
        recs = records(enc, to, two, k, blocks)
        with open(out, "a") as f:
            f.write("".join(json.dumps(r) + "\n" for r in recs))
        print(f"k={k}: {len(blocks)} blocks, {sum(r['type'] == 'hit' for r in recs)} distinct (s, g)", flush=True)


def cmd_selftest(_args):
    """rscan.c against two exact enumerations: by residue in Python, and by C over the complete windows."""
    from search import window_for
    cases = [(Encoding.standard(3), None), (Encoding.standard(4), None), (Encoding.standard(4, 2), None),
             (Encoding((1, 1, 2, 2), (0, 1, 2, 3)), None), (Encoding((1, -5, 2), (0, 2, 3)), None),
             (Encoding.standard(4, 1), Encoding.standard(4, 2))]
    nb = 0
    for enc, to in cases:
        dst = to or enc
        for k in range(1, 13):
            fast = sorted((s, C, tuple(g)) for s, C, g in scan_k(enc, dst, k, jobs=2, parts=1 + k % 3))
            slow = []
            for r in range(1 << k):
                got = block_from_r(enc, dst, k, r)
                if got:
                    slow.append((got[0], got[1], tuple(got[2])))
            assert fast == sorted(slow), (enc, k)
            byC = []
            for s in range(k + 1):
                w = window_for(enc, k, s, to)
                if w is None:
                    continue
                for C in range(w[0], w[1] + 1):
                    g = realized(enc, k, s, C, to)
                    if g is not None:
                        byC.append((s, C, tuple(g)))
            assert fast == sorted(byC), (enc, k, fast, sorted(byC))
            nb += len(fast)
    print(f"selftest ok: {len(cases)} encodings, k <= 12, {nb} blocks, three enumerations agree")


def cmd_table(args):
    from widths import measures
    rows = sorted(measures(args.files), key=lambda r: (r["n"], r["b"], r["a"]))
    f = lambda v: "-" if v is None else str(v)
    print(" n  offsets            complete<=k  ctl  gen  all   b5")
    for r in rows:
        r.pop("trace", None)
        assert r["exact_through"] == r["scanned_to"]
        print(f"{r['n']:2d}  {','.join(map(str, r['b'])):18s} {r['exact_through']:10d}  {f(r['ctl']):>3}  "
              f"{f(r['gen']):>3}  {f(r['all']):>3}  {f(r['b5']):>3}")
    if args.json:
        Path(args.json).write_text(json.dumps(rows, indent=1) + "\n")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--n", type=int, required=True)
    r.add_argument("--k", required=True)
    r.add_argument("--anchor", type=int, default=1)
    r.add_argument("--offsets")
    r.add_argument("--exps")
    r.add_argument("--to-offsets")
    r.add_argument("--to-exps")
    r.add_argument("--jobs", type=int, default=4)
    r.add_argument("--out", required=True)
    r.set_defaults(fn=cmd_run)
    t = sub.add_parser("table")
    t.add_argument("files", nargs="+")
    t.add_argument("--json")
    t.set_defaults(fn=cmd_table)
    t = sub.add_parser("selftest")
    t.set_defaults(fn=cmd_selftest)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
