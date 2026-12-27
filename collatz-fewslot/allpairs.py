#!/usr/bin/env python3
"""Blocks from each form to every form at once (rscan_any.c), for closed sets over large families of forms.

  python3 allpairs.py scan --values=0,-1,1,2,-5,-7,-10 --kmax 23 --out pairs.jsonl [--sources forms.json]
  python3 allpairs.py analyze pairs.jsonl [--K 23]

scan: for every source offset vector b in values^n (or the list in --sources) and every k <= kmax, every block
from X_i = b_i + 3^i H to any form with offsets in values. One JSON line per source: "diff" maps a target B
(comma string) to {5-cycle difference d: least k}, for pairs of blocks b -> B sharing a (k, s). Every block is
re-derived from its residue in exact integers (exact.block_from_r) and re-checked with ladder.realized.
Appends and skips sources already present. analyze: least K with a non-empty closed set (see multiform.py).
"""
from __future__ import annotations

import argparse
import itertools
import json
import subprocess
import sys
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from exact import block_from_r  # noqa: E402
from groups import cycle_type, differences  # noqa: E402
from ladder import Encoding, realized  # noqa: E402

EXE = "/tmp/fewslot-rscan-any"


def one(job):
    b, vals, kmax = job
    n = len(b)
    std = tuple(range(n))
    src = Encoding(tuple(b), std)
    diff, nblocks = {}, 0
    for k in range(1, kmax + 1):
        out = subprocess.run([EXE, str(n), str(k), "-b", ",".join(map(str, b)), "-V", ",".join(map(str, vals))],
                             check=True, capture_output=True, text=True).stdout.split("\n")
        assert any(l.startswith("D ") and l.split()[4] == str(1 << k) for l in out)
        groups = {}
        for l in out:
            if not l.startswith("H "):
                continue
            _, _k, s, r, g, B = l.split()
            s, r, g, B = int(s), int(r), [int(v) for v in g.split(",")], tuple(int(v) for v in B.split(","))
            dst = Encoding(B, std)
            got = block_from_r(src, dst, k, r)
            assert got is not None and got[0] == s and got[2] == g, (b, B, k, r)
            assert realized(src, k, s, got[1], dst) == g
            groups.setdefault((B, s), set()).add(tuple(g))
            nblocks += 1
        for (B, s), P in groups.items():
            if len(P) >= 2:
                for d in differences(P):
                    if cycle_type(d)[0] == 5:
                        diff.setdefault(",".join(map(str, B)), {}).setdefault("".join(map(str, d)), k)
    return {"b": list(b), "kmax": kmax, "blocks": nblocks, "diff": diff}


def cmd_scan(args):
    subprocess.run(["gcc", "-O3", "-march=native", "-o", EXE, str(HERE / "rscan_any.c")], check=True)
    vals = [int(v) for v in args.values.split(",")]
    srcs = [tuple(b) for b in json.load(open(args.sources))] if args.sources else list(
        itertools.product(vals, repeat=args.n))
    out = Path(args.out)
    have = set()
    if out.exists():
        have = {tuple(json.loads(l)["b"]) for l in open(out)}
    todo = [(b, vals, args.kmax) for b in srcs if b not in have]
    print(len(todo), "sources to scan", flush=True)
    with Pool(args.jobs) as pool, open(out, "a") as fh:
        for i, res in enumerate(pool.imap_unordered(one, todo, chunksize=4)):
            fh.write(json.dumps(res, separators=(",", ":")) + "\n")
            if (i + 1) % 500 == 0:
                fh.flush()
                print(i + 1, flush=True)


def load(path):
    diff = {}
    for l in open(path):
        d = json.loads(l)
        diff[tuple(d["b"])] = {tuple(int(v) for v in B.split(",")): dd for B, dd in d["diff"].items()}
    return diff


def closed(diff, K, n=5):
    fives = ["".join(map(str, p)) for p in itertools.permutations(range(n)) if cycle_type(p)[0] == 5]
    S = {F for F in diff if diff[F]}
    while S:
        bad = {F for F in S if any(not any(dd.get(d, 99) <= K for G, dd in diff[F].items() if G in S) for d in fives)}
        if not bad:
            break
        S -= bad
    return S


def cmd_analyze(args):
    diff = load(args.file)
    print(len(diff), "sources,", sum(1 for F in diff if diff[F]), "with a 5-cycle difference")
    for K in range(args.Kmin, args.K + 1):
        S = closed(diff, K)
        print("K =", K, "closed set size", len(S), sorted(S)[:6])


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("scan")
    s.add_argument("--n", type=int, default=5)
    s.add_argument("--values", required=True)
    s.add_argument("--sources")
    s.add_argument("--kmax", type=int, default=23)
    s.add_argument("--jobs", type=int, default=4)
    s.add_argument("--out", required=True)
    a = sub.add_parser("analyze")
    a.add_argument("file")
    a.add_argument("--K", type=int, default=23)
    a.add_argument("--Kmin", type=int, default=18)
    args = ap.parse_args()
    {"scan": cmd_scan, "analyze": cmd_analyze}[args.cmd](args)


if __name__ == "__main__":
    main()
