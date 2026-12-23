#!/usr/bin/env python3
"""Fast run of the rounds: no rule per tape shape, so it does not stop at a new tail.

Usage (from the repository root):
    python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/fast_rounds.py ROUNDS [MARGIN] [--tails]

Between two visits of A to the left end (head on a 1) the concrete tape is run by `bbtools.symtm`: single steps,
shift rules that cross a run in one move, and the same with 2, 3, 4 or 6 copies at a time.  When five visits in a
row have the same shape, constant changes of the exponents and step differences in arithmetic progression, K more
visits are taken at once, K as large as leaves every shrinking run above MARGIN copies (default 12).  The jump is
a heuristic, not a theorem; what supports it: the step numbers of the round starts N = 19199 and N = 28802 are
exactly those of `lean/Round.lean` and the README (1,842,640,229 and 4,516,954,072), and MARGIN 12 and 60 give the
same 2,000 rounds.

A round start is printed as  round, step, `1 (01)^4 1 (01)^(N+1) TAIL`  (the tape from the head on).
With --tails: the kinds of words between the runs of 01 in the tails, and the number of long runs per tail.

Result (23 December 2026): 2,000 rounds in about a minute, to a step number of 1,067 digits; no halt.  Every tail
is a list of runs of 01 separated by one of 14 kinds of words (`0`, `1`, `1 1`, `0 0 1 (011)^k` with k at most 9,
and these followed by `0 1`); at most 5 runs are long.  Computed, not proved.
"""
import collections, json, os, re, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../../../tools/py"))
sys.path.insert(0, os.path.join(HERE, "../../../tools/ruledraft"))
from bbtools import symtm  # noqa: E402
from bbtools.machine import Machine  # noqa: E402
from bbtools.symtm import Blank, Config, Rep  # noqa: E402
import itersym  # noqa: E402

M = "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---"
MM = Machine.parse(M)
_args = [x for x in sys.argv[1:] if not x.startswith("--")]
MARGIN = int(_args[1]) if len(_args) > 1 else 12
JUMP = True

def at_left(c):
    if not (c.state == 0 and len(c.left) == 1 and isinstance(c.left[0], Blank)): return False
    t = c.right[0]
    return t == 1 or (isinstance(t, Rep) and t.word[0] == 1)

FAIL = set()
def regroup(c, side, p):
    c2 = c.copy()
    if side == "r":
        rep = c2.right[0]; q, r = divmod(rep.n.k, p)
        c2.right = [Rep(rep.word * p, symtm.lin(q))] + list(rep.word) * r + c2.right[1:]
    else:
        rep = c2.left[-1]; q, r = divmod(rep.n.k, p)
        c2.left = c2.left[:-1] + list(rep.word) * r + [Rep(rep.word * p, symtm.lin(q))]
    return c2

def cross_any(c):
    """a shift rule, after a re-bracketing or with p copies at a time if need be; True if the configuration moved"""
    if symtm.try_cross(MM, c) is not None: return True
    c2 = c.copy()
    if symtm.try_rotate(c2) is not None and symtm.try_cross(MM, c2) is not None:
        c.left, c.right, c.steps = c2.left, c2.right, c2.steps; return True
    for side in "rl":
        t = (c.right[0] if c.right else None) if side == "r" else (c.left[-1] if c.left else None)
        if not isinstance(t, Rep) or t.n.k < 12: continue
        near = tuple(x for x in (c.left[-3:] if side == "r" else c.right[:3]) if isinstance(x, int))
        for p in (2, 3, 4, 6):
            key = (c.state, side, t.word, p, near)
            if key in FAIL: continue
            c2 = regroup(c, side, p)
            ok = symtm.try_cross(MM, c2) is not None
            if not ok:
                c3 = c2.copy()
                if symtm.try_rotate(c3) is not None and symtm.try_cross(MM, c3) is not None:
                    c2, ok = c3, True
            if ok:
                c.left, c.right, c.steps = c2.left, c2.right, c2.steps; return True
            FAIL.add(key)
    return False

def run2(c, stop, max_moves=5000000):
    for _ in range(max_moves):
        if stop(c): return c
        if not cross_any(c): symtm.step(MM, c)
    raise RuntimeError("no stop")

def show(c):
    out = []
    for t in c.right:
        if isinstance(t, Blank): break
        out.append(f"({''.join(map(str, t.word))})^{t.n.k}" if isinstance(t, Rep) else str(t))
    return " ".join(out)

def main(limit_rounds, log):
    c = Config.parse("0^inf A> 0^inf")
    t = 0; hist = []; rounds = 0; visits = 0; t0 = time.time(); jumps = 0
    while rounds < limit_rounds:
        start_steps = c.steps.k
        first = [True]
        def stop(x):
            if first[0]:
                first[0] = False; return False
            return at_left(x)
        run2(c, stop)
        c = itersym.nf(c)
        visits += 1
        sig = itersym.shape(c); es = [e.k for e in itersym.exps(c)]; st = c.steps.k
        hist.append((sig, es, st)); hist = hist[-5:]
        s = show(c)
        if s.startswith("1 (01)^4 1 "):
            rounds += 1
            log(rounds, st, s, round(time.time() - t0, 1), visits, jumps)
        if JUMP and len(hist) == 5 and all(h[0] == sig for h in hist):
            d = [[b - a for a, b in zip(hist[i][1], hist[i + 1][1])] for i in range(4)]
            ds = [hist[i + 1][2] - hist[i][2] for i in range(4)]
            if d[0] == d[1] == d[2] == d[3] and ds[1] - ds[0] == ds[2] - ds[1] == ds[3] - ds[2]:
                dd = d[0]; q = ds[1] - ds[0]
                ks = [(e - MARGIN) // -x for e, x in zip(es, dd) if x < 0]
                K = min(ks) if ks else 0
                if K >= 2:
                    es2 = [e + K * x for e, x in zip(es, dd)]
                    c = itersym.with_exps(c, es2)
                    c.steps = symtm.lin(st + K * ds[3] + q * K * (K + 1) // 2)
                    hist = []; jumps += 1; visits += K
    return c


def tails(rows):
    lits, depth, kmax = collections.Counter(), collections.Counter(), 0
    for _, _, rest in rows:
        tail = re.match(r"1 \(01\)\^4 1 \(01\)\^(\d+) ?(.*)", rest).group(2)
        parts = re.split(r"\(01\)\^(\d+)", tail)
        for i in range(0, len(parts), 2):
            lits[re.sub(r"\(011\)\^\d+", "(011)^k", parts[i].strip())] += 1
        kmax = max([kmax] + [int(k) for k in re.findall(r"\(011\)\^(\d+)", tail)])
        depth[sum(1 for i in range(1, len(parts), 2) if int(parts[i]) >= 40)] += 1
    print(len(lits), "kinds of words between the runs of 01 (k free); largest k", kmax)
    for w, n in lits.most_common():
        print("   %6d  %r" % (n, w))
    print("long runs (40 copies or more) per tail:", sorted(depth.items()))


if __name__ == "__main__":
    rows = []

    def log(r, st, s, sec, v, j):
        rows.append((r, st, s))
        if "--tails" not in sys.argv:
            print(r, st, s, flush=True)
    main(int(_args[0]), log)
    print(f"{len(rows)} rounds, last step has {len(str(rows[-1][1]))} digits, no halt")
    if "--tails" in sys.argv:
        tails(rows)
