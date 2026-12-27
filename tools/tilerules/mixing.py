#!/usr/bin/env python3
"""Sort the rules found by tilerules: how many different actions do long rows of moves leave behind?

    ./tilerules 20000000 < machines.txt | python3 mixing.py [MIN_SHARE] > results.txt

600 random rows of n moves (n = 32, 128) go through up to 40 random tiles each. What is sent on is compared by its action on
the next 6 tiles (5 with more than two kinds of tile). Few different actions that do not grow with n: the rule is regular. Many
that grow with n: it mixes. This is a measurement on random rows, not a proof and not a statement about the machine's own run.
"""
import random
import sys
from functools import lru_cache


def load(line):
    words = line.split()
    rules = {}
    for r in words[words.index("|") + 1:]:
        left, right = r.split(">")
        w = len(left) - 1
        rules[left[0], left[1:]] = right[:w], right[w:]
    return float(words[0]), words[1], rules


def measure(rules):
    moves = sorted({q for q, _ in rules})
    tiles = sorted({t for _, t in rules})

    def through(row, tile):
        sent = ""
        for q in row:
            tile, s = rules[q, tile]
            sent += s
        return sent, tile

    @lru_cache(300000)
    def action(row, depth):
        if not row or not depth:
            return 0
        parts = [through(row, t) for t in tiles]
        out = tuple((t, action(sent, depth - 1)) for sent, t in parts)
        return 0 if out == tuple((t, 0) for t in tiles) else out

    random.seed(1)
    counts = []
    for n in (32, 128):
        seen = set()
        for _ in range(600):
            row = "".join(random.choice(moves) for _ in range(n))
            for _ in range(40):
                row = through(row, random.choice(tiles))[0]
                if len(row) > 400:
                    break
            seen.add(action(row[:400], 5 if len(tiles) > 2 else 6))
        counts.append(len(seen))
    return counts


def main():
    least = float(sys.argv[1]) if len(sys.argv) > 1 else 0.25
    out = []
    for line in sys.stdin:
        if "|" not in line:
            continue
        share, machine, rules = load(line)
        if share >= least:
            a, b = measure(rules)
            out.append((b, a, share, machine, line.split("|")[1].strip()))
    for b, a, share, machine, rules in sorted(out, reverse=True):
        print(f"{a:3d} {b:3d} {share:.2f} {machine} {rules}")


if __name__ == "__main__":
    main()
