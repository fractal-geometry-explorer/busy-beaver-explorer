"""Fit a cellular-automaton rule to the round trips of a sweeping machine.

Take the tape at consecutive returns of the head to one end (`snapturn.c`, one snapshot per round trip) and look for
a radius R and a table f such that, for every cell p well inside the part of the tape the trip rewrote,

    target[p] = f(source[p + d - R], ..., source[p + d + R])

where (source, target) = (earlier, later) snapshot for a forward rule and (later, earlier) for a backward one (a
rule that is local only backwards in time, such as a running XOR, is found that way).  The shift d may change from
trip to trip (the tape grows at the ends and the letter grid moves); it is searched within +-D of the change of the
end the snapshots are taken at, and a beam search keeps the tables that agree on all trips so far.  The smallest R
that works is reported, with the table, the number of distinct windows used, and a test on the last third of the
trips (fitted on the first two thirds): wrong predictions and windows never seen in training.

A fit is evidence, not proof: it says the rewriting is a fixed local rule on this stretch of the run.  For the
proof, find the macro rules of the sweeps (`tools/py/bbtools/symtm.py`) and show the round trip is the rule, as
`holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/lean/Bulk.lean` does for the running XOR.

usage (from this folder):
  python3 cafit.py [--steps N] [--rows K] [--margin M] [--mode T|E] [--side L|R|LR] [--rmax R] MACHINE ...
prints one JSON line per machine and side.  `--affine` adds, for each table, whether it is affine over GF(2) in the
window cells (cell-level only: a rule that is linear on multi-cell letters is usually not linear on cells).
"""
import argparse
import json
import os
import subprocess
import sys
from collections import Counter

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SNAP = os.path.join(HERE, "snapturn")


def build():
    src = os.path.join(HERE, "snapturn.c")
    if not os.path.exists(SNAP) or os.path.getmtime(SNAP) < os.path.getmtime(src):
        subprocess.run(["gcc", "-O2", "-o", SNAP, src], check=True)


def snapshots(tm, steps, side, mode="T", gap=40):
    """[(step, lo, hi, cells, (xl, xh))]: the tape at each event on `side`, and the cells the trip ending there could
    have rewritten without touching the mixed region around the turn."""
    out = subprocess.run([SNAP, tm, str(steps), "10000000", mode, str(gap)], capture_output=True, text=True,
                         check=True).stdout.split("\n")
    rows = []
    for ln in out:
        p = ln.split()
        if len(p) != 9 or p[0] != side:
            continue
        lo, hi, far, turn = int(p[2]), int(p[3]), int(p[6]), int(p[7])
        if mode == "T":
            xl, xh = (turn + gap + 5, far) if side == "L" else (far, turn - gap - 5)
        else:
            xl, xh = (-10 ** 9, far) if side == "L" else (far, 10 ** 9)
        rows.append((int(p[1]), lo, hi, np.frombuffer(p[8].encode(), dtype=np.uint8) - 48, (xl, xh)))
    return rows


def windows(a, lo_a, hi_a, b, lo_b, hi_b, d, R, M, xl, xh):
    """Keys (source windows as integers) and values (target cells) for target cells x, source cells x+d-R..x+d+R."""
    xmin = max(lo_b + M, lo_a + M + R - d, xl + M, xl + M + R - d)
    xmax = min(hi_b - M, hi_a - M - R - d, xh - M, xh - M - R - d)
    if xmax < xmin:
        return None, None
    x = np.arange(xmin, xmax + 1)
    key = np.zeros(len(x), dtype=np.int64)
    for j in range(-R, R + 1):
        key = key * 2 + a[x + d + j - lo_a]
    return key, b[x - lo_b].astype(np.int8)


def trip_pairs(rows, direction):
    pairs = []
    for (s0, lo0, hi0, a, e0), (s1, lo1, hi1, b, e1) in zip(rows, rows[1:]):
        xl, xh = max(e0[0], e1[0]), min(e0[1], e1[1])
        if direction < 0:
            (lo0, hi0, a), (lo1, hi1, b) = (lo1, hi1, b), (lo0, hi0, a)
        pairs.append((a, lo0, hi0, b, lo1, hi1, xl, xh))
    return pairs


def fit(rows, R, direction, M=60, D=16, beam=6):
    """Smallest table (fewest windows) of radius R consistent with every trip, or None."""
    best = None
    for anchor in ("L", "R"):
        states = [(np.full(1 << (2 * R + 1), -1, dtype=np.int8), [], 0)]
        for (a, lo0, hi0, b, lo1, hi1, xl, xh) in trip_pairs(rows, direction):
            base = (lo0 - lo1) if anchor == "L" else (hi0 - hi1)
            ws = []
            for dd in range(-D, D + 1):
                k, v = windows(a, lo0, hi0, b, lo1, hi1, base + dd, R, M, xl, xh)
                if k is None:
                    continue
                u = np.unique(k * 2 + v)
                if len(np.unique(u >> 1)) != len(u):
                    continue                      # this shift is not even consistent within the trip
                ws.append((dd, u, len(k)))
            cand = []
            for si, (tbl, ds, tot) in enumerate(states):
                for dd, u, nn in ws:
                    k = u >> 1
                    v = (u & 1).astype(np.int8)
                    t = tbl[k]
                    if np.any((t >= 0) & (t != v)):
                        continue
                    cand.append((int((t < 0).sum()), abs(dd), si, dd, k, v, nn))
            if not cand:
                states = None
                break
            cand.sort(key=lambda c: c[:2])
            nxt, seen = [], set()
            for _, _, si, dd, k, v, nn in cand:
                tbl, ds, tot = states[si]
                t2 = tbl.copy()
                t2[k] = v
                sig = hash(t2.tobytes())
                if sig in seen:
                    continue
                seen.add(sig)
                nxt.append((t2, ds + [dd], tot + nn))
                if len(nxt) >= beam:
                    break
            states = nxt
        if states:
            tbl, ds, tot = states[0]
            nk = int((tbl >= 0).sum())
            if best is None or nk < best[0]:
                best = (nk, anchor, ds, tot, tbl)
    return best


def validate(rows, R, direction, anchor, tbl, M=60, D=16):
    """(wrong, unseen, cells) on held-out trips, each trip at its best shift."""
    bad = unk = tot = 0
    for (a, lo0, hi0, b, lo1, hi1, xl, xh) in trip_pairs(rows, direction):
        base = (lo0 - lo1) if anchor == "L" else (hi0 - hi1)
        best = None
        for dd in range(-D, D + 1):
            k, v = windows(a, lo0, hi0, b, lo1, hi1, base + dd, R, M, xl, xh)
            if k is None:
                continue
            t = tbl[k]
            r = (int(((t >= 0) & (t != v)).sum()), int((t < 0).sum()), len(k))
            if best is None or r[:2] < best[:2]:
                best = r
        if best:
            bad, unk, tot = bad + best[0], unk + best[1], tot + best[2]
    return bad, unk, tot


def affine(table):
    """Is the table c + a.w over GF(2) for some c, a?  (Gaussian elimination on the observed windows.)"""
    rows = [[1] + [int(c) for c in w] + [v] for w, v in table.items()]
    A = np.array(rows, dtype=np.uint8)
    m, r = A.shape[1] - 1, 0
    for c in range(m):
        piv = [i for i in range(r, len(A)) if A[i, c]]
        if not piv:
            continue
        A[[r, piv[0]]] = A[[piv[0], r]]
        for i in range(len(A)):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        r += 1
    return not any(A[i, :m].sum() == 0 and A[i, m] for i in range(len(A)))


def run(tm, side, steps=30_000_000, nrows=40, M=60, mode="T", rmax=10):
    rows = snapshots(tm, steps, side, mode)[-nrows:]
    out = dict(machine=tm, side=side, mode=mode, steps=steps, margin=M)
    if len(rows) < 12:
        out["note"] = f"only {len(rows)} snapshots"
        out["fits"] = []
        return out
    out.update(trips=len(rows) - 1, width=len(rows[-1][3]), last_step=rows[-1][0])
    train, test = rows[:2 * len(rows) // 3], rows[2 * len(rows) // 3 - 1:]
    for R in range(rmax + 1):
        fits = []
        for direction in (1, -1):
            b = fit(train, R, direction, M)
            if not b:
                continue
            nk, anchor, ds, tot, tbl = b
            vb, vu, vt = validate(test, R, direction, anchor, tbl, M)
            table = {format(int(i), f"0{2 * R + 1}b"): int(tbl[i]) for i in np.nonzero(tbl >= 0)[0]}
            fits.append(dict(R=R, direction="forward" if direction > 0 else "backward", anchor=anchor, windows=nk,
                             train_cells=tot, shifts=dict(Counter(ds)), test_wrong=vb, test_unseen=vu,
                             test_cells=vt, affine=affine(table), table=table if nk <= 64 else None))
        if fits:
            out["fits"] = fits
            return out
    out["fits"] = []
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("machines", nargs="+")
    ap.add_argument("--steps", type=int, default=30_000_000)
    ap.add_argument("--rows", type=int, default=40)
    ap.add_argument("--margin", type=int, default=60)
    ap.add_argument("--mode", default="T", choices=["T", "E"])
    ap.add_argument("--side", default="LR")
    ap.add_argument("--rmax", type=int, default=10)
    a = ap.parse_args()
    build()
    for tm in a.machines:
        for side in a.side:
            print(json.dumps(run(tm, side, a.steps, a.rows, a.margin, a.mode, a.rmax)), flush=True)


if __name__ == "__main__":
    sys.exit(main())
