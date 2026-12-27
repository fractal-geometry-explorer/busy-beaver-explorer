"""The run of the twins round by round (a round goes from one stack that is emptied on blank tape to the next).

  1. the stacks at the ends of the rounds to step 10^E: (od)^k, then blocks of digits z, o between single d, then a top of
     mostly d; how much they grow, and how much of one is left two rounds later
  2. the words that begin 011, the only ones on which emptying the stack can lead to a halt: how many visits the stack
     would take there, and whether they come before the last push other than a d (after it the word is read in units of three
     cells, which never begin 011: lean/Units.lean)
  3. random starting stacks on blank tape: in which round the machine halts from them
Builds lean/Rounds.lean with leanc.
usage: python3 rounds.py [E] [SECONDS]   (about a minute; default 100, and 50 seconds for part 3)"""
import collections
import os
import random
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
LIB = os.path.join(HERE, *[".."] * 3, "tools", "lean")


def build(d):
    env = dict(os.environ, LEAN_PATH=os.path.join(LIB, "out"))
    src = [(LIB, "TM/Basic.lean"), (LIB, "TM/Multiplier.lean"), (os.path.join(HERE, "..", "lean"), "Rounds.lean")]
    out = [os.path.join(d, os.path.basename(f)[:-4] + "c") for _, f in src]
    for (cwd, f), c in zip(src, out):
        subprocess.run(["lean", f, "-c", c], cwd=cwd, env=env, check=True)
    prefix = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True).stdout.strip()
    exe = os.path.join(d, "rounds")
    subprocess.run([os.path.join(prefix, "bin", "leanc"), "-O3", "-o", exe, *out], check=True)
    return exe


def shape(s):
    """(k, the lengths of the blocks of digits between single d's, bottom first)"""
    k = len(re.match("(od)*", s).group()) // 2
    return k, [len(b) for b in s[2 * k:].split("d")]


def run(m, lines):
    rows = []
    for line in lines:
        f = line.split()
        ev = [tuple(map(int, e.split(":"))) for e in f[4].split(",")] if len(f) > 4 else []
        rows.append((int(f[0]), int(f[1]), int(f[2]), f[3], ev))
    print(f"== twin {m}: {len(rows)} rounds to step 10^{rows[-1][1]}")
    grow = collections.Counter(len(b[3]) - len(a[3]) for a, b in zip(rows[20:], rows[21:]))
    print("  tokens gained in a round, rounds from 20 on:", dict(sorted(grow.items())))
    for r in (50, 100, 150, len(rows) - 1):
        if r < len(rows):
            k, b = shape(rows[r][3])
            print(f"  round {r}: {len(rows[r][3])} tokens, {rows[r][3].count('d')} of them d; k = {k}, blocks {b[:12]} ...")
    same = []
    for a, b in zip(rows[20:], rows[22:]):
        (k, x), (j, y) = shape(a[3]), shape(b[3])
        n = 1
        while k == j and n < min(len(x), len(y)) and x[n] == y[n]:
            n += 1
        same.append((sum(x[:n]) + n - 1) / len(a[3]) if k == j else 0)
    print(f"  part of the stack whose block lengths (but the first) are the same two rounds later, from round 20:"
          f" median {sorted(same)[len(same) // 2]:.2f}; none of it in {same.count(0)} of {len(same)} rounds")
    late = [(r, L, c, al) for r, _, al, _, ev in rows for L, c in ev if r >= 20]
    print(f"  words 011 from round 20 on: {len(late)}, in {len({r for r, *_ in late})} rounds;"
          f" after the last push other than a d: {sum(L < al for _, L, _, al in late)}")
    least = {}
    for r, _, _, _, ev in rows:
        for _, c in ev:
            least[r // 30 * 30] = min(least.get(r // 30 * 30, 9999), c - 1)
    print("  least k with room for 2^k visits at a word 011, by first round of 30 (-1: none):", least)


def stack(rng):
    return "".join(rng.choice("zod" if rng.random() < .6 else "zo") for _ in range(rng.randint(6, 16)))


def starts(m, stacks, out):
    got = [(s, *a.split()) for s, a in zip(stacks, out)]
    live = [g for g in got if g[1] in ("ok", "halt")]
    halts = collections.Counter(int(g[2]) for g in live if g[1] == "halt")
    print(f"== twin {m}: {len(live)} random stacks of 6 to 16 tokens that take a visit; the machine halts from {sum(halts.values())} of them")
    alive = len(live)
    for lo, hi in ((0, 5), (5, 10), (10, 20), (20, 40), (40, 61)):
        k = sum(halts[i] for i in range(lo, hi))
        print(f"  rounds {lo} to {hi - 1}: {k} of {alive}")
        alive -= k


if __name__ == "__main__":
    E = sys.argv[1] if len(sys.argv) > 1 else "100"
    T = sys.argv[2] if len(sys.argv) > 2 else "50"
    with tempfile.TemporaryDirectory() as d:
        exe = build(d)
        S, P = {}, {}
        for i, m in enumerate("DF"):
            rng = random.Random(i)
            S[m] = [stack(rng) for _ in range(40000)]
            with open(os.path.join(d, m), "w") as f:
                f.write("\n".join(S[m]) + "\n")
            for what, cmd in (("run", [exe, m, "run", E]), ("from", ["timeout", T, exe, m, "from", "60"])):
                with open(os.path.join(d, m)) as f, open(os.path.join(d, m + what), "w") as g:
                    P[m, what] = subprocess.Popen(cmd, stdin=f, stdout=g)
        for p in P.values():
            p.wait()
        for what, show in (("run", run), ("from", lambda m, x: starts(m, S[m], x))):
            for m in "DF":
                with open(os.path.join(d, m + what)) as f:
                    show(m, f.read().splitlines())
