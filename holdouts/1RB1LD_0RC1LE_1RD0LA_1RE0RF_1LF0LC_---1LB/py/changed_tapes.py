#!/usr/bin/env python3
"""Change the numbers on real tapes of this machine at random and count how many of the changed tapes halt.

  g++ -O2 -std=c++17 -o runjump tools/runjump/runjump.cpp -lgmpxx -lgmp
  python3 changed_tapes.py ./runjump big 200 1     # every number of 6 digits or more times 10^u, u uniform in [-2, 2]
  python3 changed_tapes.py ./runjump tiny 200 1    # every such number replaced by one from 1 to 100
  python3 changed_tapes.py ./runjump small 200 1   # one of the short runs (below 1,000) made 1 shorter or 1 to 2 longer

The tapes are taken from the real run at its jumps over rounds, with numbers of 7 to about 60 digits. Each changed tape runs
for 40 such jumps or 3 seconds. A finite test: "no halt" is not a proof."""
import collections, os, random, subprocess, sys, tempfile

MACHINE = "1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB"
exe, mode, tapes, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
random.seed(seed)


def run(seconds, **env):
    return subprocess.run([exe, MACHINE, str(seconds)], env=dict(os.environ, **env), capture_output=True, text=True).stdout


with tempfile.TemporaryDirectory() as d:
    raw = os.path.join(d, "raw")
    run(60, RAW=raw, MAXJ="1200")
    lines = [l.split() for l in open(raw)][300:]
halts, total = collections.Counter(), collections.Counter()
for _ in range(tapes):
    t = list(random.choice(lines))
    counts, half, start = [], -1, 0
    for i, x in enumerate(t):
        if x == "|":
            half, start = half + 1, i
        elif half >= 0 and (i - start) % 2 == 0:
            counts.append((i, half, i == start + 2))
    what = "all"
    if mode == "small":
        i, half, first = random.choice([c for c in counts if len(t[c[0]]) < 4])
        t[i] = str(int(t[i]) + (random.choice([-1, 1, 2]) if int(t[i]) > 1 else random.choice([1, 2])))
        what = "%s, %s, word %s" % ("right" if half else "left", "at the end" if first else "inside", t[i - 1])
    else:
        for i, _, _ in counts:
            if len(t[i]) >= 6:
                t[i] = str(int(t[i]) * int(10 ** (6 + random.uniform(-2, 2))) // 10 ** 6 if mode == "big" else random.randint(1, 100))
    total[what] += 1
    halts[what] += "HALT" in run(3, INIT=" ".join(t), MAXJ="40")
print(mode, "seed", seed, "tapes", sum(total.values()), "halts", sum(halts.values()))
for w, n in total.most_common():
    if halts[w]:
        print("  %s: %d of %d" % (w, halts[w], n))
