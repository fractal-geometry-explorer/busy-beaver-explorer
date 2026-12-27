"""The run of the twins round by round, far past rounds.py (a round goes from one empty stack to the next).

For each word that begins 011, the only ones on which emptying the stack can lead to a halt, it looks at the stack there:
  1. the first long block of digits: its length against the number of the round
  2. the blocks after it: how many are the same as two rounds earlier
  3. rows of `d` inside the stack: how often the longest one has n tokens (a halt needs so many `d` below the last
     digits that one visit empties the stack)
  4. the room: how many visits the stack takes there
Builds lean/BlockRounds.lean with leanc.
usage: python3 block_rounds.py [ROUNDS]   (default 1000: under a minute, both twins at the same time)"""
import collections
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
LIB = os.path.join(HERE, *[".."] * 3, "tools", "lean")
FIRST = {"D": 4, "F": 1}  # the place of the long block: behind the single digits at the bottom


def build(d):
    env = dict(os.environ, LEAN_PATH=os.path.join(LIB, "out"))
    src = [(LIB, "TM/Basic.lean"), (LIB, "TM/Multiplier.lean"), (LIB, "TM/MultiplierBlocks.lean"),
           (os.path.join(HERE, "..", "lean"), "BlockRounds.lean")]
    out = [os.path.join(d, os.path.basename(f)[:-4] + "c") for _, f in src]
    for (cwd, f), c in zip(src, out):
        subprocess.run(["lean", f, "-c", c], cwd=cwd, env=env, check=True)
    prefix = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True).stdout.strip()
    exe = os.path.join(d, "rounds")
    subprocess.run([os.path.join(prefix, "bin", "leanc"), "-O3", "-o", exe, *out], check=True)
    return exe


def show(m, lines):
    rows = [(int(f[0]), int(f[1]), int(f[2]), f[3:]) for f in map(str.split, lines) if f[0] != "none"]
    stuck = [x for x in lines if x.startswith("none")]
    print(f"== twin {m}: {len(rows)} words 011 in {len({r for r, *_ in rows})} rounds up to round {rows[-1][0]},"
          f" step 2^{rows[-1][2]};", "no halt" if not stuck else stuck)
    late = [x for x in rows if x[0] >= 200]
    digs = {r: [int(t) for t in s if t.isdigit()] for r, _, _, s in late}
    off = collections.Counter(2 * b[FIRST[m]] - r for r, b in digs.items() if len(b) > FIRST[m])
    print("  twice the first long block minus the round, from round 200:", dict(off))
    parts = []
    for r, b in digs.items():
        if r - 2 in digs:
            a, n = digs[r - 2], FIRST[m] + 1
            while n < min(len(a), len(b)) and a[n] == b[n]:
                n += 1
            parts.append((n / len(a), len(a) - n))
    parts.sort()
    print(f"  blocks after it that are the same two rounds later: least {parts[0][0]:.2f}, median {parts[len(parts) // 2][0]:.2f}"
          f" of all; at most {max(p[1] for p in parts)} differ ({len(parts)} pairs of rounds)")
    longest = collections.Counter(max([int(t[1:]) for t in s if t[0] == "d"], default=0) for r, _, _, s in rows if r >= 50)
    print("  longest row of d in the stack, from round 50:", dict(sorted(longest.items())))
    low = min((k / r, k, r) for r, k, _, _ in late)
    print(f"  room from round 200 on: at least 2^({low[0]:.2f} r) in round r (least at round {low[2]}: 2^{low[1] - 1})")
    for a in range(200, rows[-1][0], 200):
        part = [(k - 1, r) for r, k, _, _ in late if a <= r < a + 200]
        if part:
            print(f"    rounds {a} to {a + 199}: least room 2^{min(part)[0]} (round {min(part)[1]})")


if __name__ == "__main__":
    R = sys.argv[1] if len(sys.argv) > 1 else "1000"
    with tempfile.TemporaryDirectory() as d:
        exe = build(d)
        ps = {m: subprocess.Popen([exe, m, R], stdout=subprocess.PIPE, text=True) for m in "DF"}
        for m, p in ps.items():
            show(m, p.communicate()[0].splitlines())
