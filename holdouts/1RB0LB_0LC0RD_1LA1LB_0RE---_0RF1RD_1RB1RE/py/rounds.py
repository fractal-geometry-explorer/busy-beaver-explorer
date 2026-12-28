#!/usr/bin/env python3
"""Split runs of the separator lists into rounds, from one moment without walls to the next, and count
how many rounds end in a halt.  Random starts: 1 to 8 gaps of 1 to 40.  A round begins at the first
such moment after the sweep number has grown by a good factor (exponent by 2 % and 0.5), so moments close together count once.

build: clang++ -O2 -DW=20 -o wallev holdouts/1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/c/wallev.cpp
usage: rounds.py ./wallev EVENTS STARTS [SEED]      (./wallev 3e6 700 5: 7 minutes on 4 cores)
"""
import math, os, random, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor


def start():
    n = random.randint(1, 8)
    return "1 .0 " + " .0 ".join(str(random.randint(1, 40)) for _ in range(n))


def run(args):
    exe, events, s = args
    out = subprocess.run([exe, events, s], env={**os.environ, "ROUNDS": "1"}, capture_output=True, text=True).stdout
    clears = [(float(e), int(v), int(g)) for e, v, g in re.findall(r"clear e=(\S+) ev=(\d+) gaps=(\d+)", out)]
    halt = re.search(r"UNKNOWN wall 1 at bounce (\d+) event (\d+)", out)
    end = re.search(r"events (\d+) bounce \S+ \(10\^(\S+)\)", out)
    if halt:
        return clears, True, int(halt[2]), len(halt[1]) - 1.0
    assert end and "UNKNOWN" not in out, out[-300:]
    return clears, False, int(end[1]), float(end[2])


def chance(items):
    """Kaplan-Meier: items (length, kind) with kind halt / clear / cut; chance that the round halts,
    and the share still undecided at the longest length seen."""
    left, alive, p = len(items), 1.0, 0.0
    for _, kind in sorted(items):
        if kind == "halt":
            p += alive / left
        if kind != "cut":
            alive *= 1 - 1 / left
        left -= 1
    return p, alive


def main():
    exe, events, n = os.path.abspath(sys.argv[1]), sys.argv[2], int(sys.argv[3])
    random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 5)
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        runs = list(pool.map(run, [(exe, events, start()) for _ in range(n)]))
    print(f"{n} starts, {sum(h for _, h, _, _ in runs)} halted")
    bins, growth = {}, []
    for clears, halted, last, _ in runs:
        for i, (e, v, gaps) in enumerate(clears):
            if i + 1 < len(clears):
                item = ((clears[i + 1][1] - v) / gaps, "clear")
                if gaps >= 512:
                    growth.append(clears[i + 1][0] / e)
            else:
                item = ((last - v) / gaps, "halt" if halted else "cut")
            bins.setdefault(int(math.log2(gaps)), []).append(item)
    def line(name, items):
        k = [x[1] for x in items]
        p, left = chance(items)
        print(f"{name:>16} {len(k):6} {k.count('halt'):6} {k.count('cut'):6} {p:8.3f} {left:10.2f}")
    print(f"{'gaps at start':>16} {'rounds':>6} {'halted':>6} {'cut':>6} {'P(halt)':>8} {'undecided':>10}")
    for b in sorted(bins):
        line(f"{2**b}-{2**(b+1)-1}", bins[b])
    line("512-8191", sum((bins.get(b, []) for b in range(9, 13)), []))
    growth.sort()
    if growth:
        print(f"exponent at the next round / at this one, from 512 gaps on: median {growth[len(growth) // 2]:.2f}")
    # chance to halt while the exponent doubles, for runs that got past 10^E
    for lo in (5, 10, 20, 40):
        items = [(min(e, 2 * lo), "halt" if h and e < 2 * lo else "cut") for _, h, _, e in runs if e >= lo]
        if items:
            print(f"halt between 10^{lo} and 10^{2 * lo} sweeps: {chance(items)[0]:.3f} of {len(items)} runs")


if __name__ == "__main__":
    main()
