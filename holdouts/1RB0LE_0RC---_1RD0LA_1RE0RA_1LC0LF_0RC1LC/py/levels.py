"""Walls with several markers, followed with c/runs.cpp.

    levels.py RUNS check N [SEED]     N random walls with 1 to 4 markers, 1,500 bounces each, every bounce compared
                                      with the machine
    levels.py RUNS wall N [SEED]      N walls with a marker near the left end and a second one further right,
                                      20,000 bounces each: how far apart they are (separately when all values
                                      between them are 1), how many irregular blocks there are

RUNS is the compiled c/runs.cpp."""
import collections
import random
import subprocess
import sys


def part(n, values):
    return [x for _ in range(n) for x in (random.choice(values), "0")]


def run(runs, bounces, wall, mode):
    return subprocess.run([runs, str(bounces), "-", " ".join(wall), mode], capture_output=True, text=True).stdout


def check(runs, n):
    count = collections.Counter()
    for _ in range(n):
        wall = random.choice([["0"], ["0"], ["[4]", "0"], ["[8]", "0"], ["0", "0", "0", "<1>", "0"]])[:]
        for _ in range(random.randint(1, 3)):
            wall += part(random.randint(1, 6), "1112234") + random.choice([[], ["0", "0"]])
            wall += ["<%s>" % random.choice("01123"), "0"]
        wall += part(random.randint(3, 9), "1112234")[:-1]
        out = run(runs, 1500, wall, "1")
        if "stopped after" not in out:
            count["walls WRONG or halting"] += 1
            print(" ".join(wall), out[-300:])
            continue
        count["walls all right"] += 1
        count["bounces"] += 1500
        count["of them without a rule"] += int(out.split("blocks, ")[-1].split()[0])
    print(dict(count))


def wall(runs, n):
    most, end, jumps, close = collections.Counter(), collections.Counter(), [], collections.Counter()
    for _ in range(n):
        between = part(random.randint(3, 14), "1111223")
        w = "0 0 0 <1> 0".split() + between + "0 0 <1> 0".split()
        w += part(random.randint(15, 40), "1111223")[:-1]
        out = run(runs, 20000, w, "2")
        k, last, pair = 0, None, False
        for line in out.split("\n"):
            if line.startswith("M "):
                left, what = line.split(" ; ")
                f = left.split()
                at = [int(x.split(":")[0]) for x in f[3:]]
                if int(f[1]) > 200:
                    k = max(k, len(at))
                    pair = pair or any(b - a <= 20 and a > 12 for a, b in zip(at, at[1:]))
                    if len(at) == 2 and what == "flip" and last and len(last) == 2 and at[1] > 60:
                        jumps.append(at[1] / last[1])
                last = at
        most[k] += 1
        close["only 1s between" if set(between) <= {"0", "1"} else "other", "close" if pair else "far"] += 1
        end["halts" if "HALTS" in out else "stopped early" if "stopped after" not in out else len(last)] += 1
    print(n, "walls; most irregular blocks at once:", dict(most), "; at the end:", dict(end))
    print("place of the outer marker after / before a flip of both levels: %d flips, least %.2f, mean %.2f, most %.2f"
          % (len(jumps), min(jumps), sum(jumps) / len(jumps), max(jumps)))
    print("two irregular blocks at most 20 places apart, past place 12:", dict(close))


if __name__ == "__main__":
    random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    {"check": check, "wall": wall}[sys.argv[2]](sys.argv[1], int(sys.argv[3]))
