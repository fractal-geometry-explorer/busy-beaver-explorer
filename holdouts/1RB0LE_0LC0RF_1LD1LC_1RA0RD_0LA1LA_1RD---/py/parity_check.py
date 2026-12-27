#!/usr/bin/env python3
"""Compare the parity rule (README, "The left side is linear modulo 2") with the raw machine.

    python3 parity_check.py [LEVELS]        # default 1500; the raw run is 1.5*10^9 steps

parity_levels gives, for each level, where the settled signal starts and the parity of the settled block.  From that alone
the signal of every level is computed, and it must appear in the letters that the raw machine sends over that boundary,
from the place where the raw letters become whole tokens (eF eA, or cD dA).
"""
import os, re, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
K = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
N = 6 * K                                               # tokens kept of each signal


def run(exe, *args):
    return subprocess.run([exe, *map(str, args)], capture_output=True, text=True, check=True).stdout.split("\n")


with tempfile.TemporaryDirectory() as tmp:
    subprocess.run(["g++", "-O2", "-w", "-o", f"{tmp}/levels", f"{here}/../c/parity_levels.cpp"], check=True)
    subprocess.run(["gcc", "-O2", "-o", f"{tmp}/letters", f"{here}/../c/bond_letters.c"], check=True)
    rows = run(f"{tmp}/levels", 13 * K, K, K)
    raw = run(f"{tmp}/letters", 1_500_000_000, K)

level = {}                                              # level -> offset, tokens used, parity, those tokens
for line in rows:
    m = re.match(r"(-\d+) off (\d+) k (\d+) p(\d) (\S*)", line)
    if m:
        level[(-3 - int(m[1])) // 4] = int(m[2]), int(m[3]), int(m[4]), m[5]


def text(bits):
    return "".join("10" if b else "0" for b in bits)


bits, agree, shortest = [1] * N, 0, N
for k in range(K):
    off, used, parity, _ = level[k]
    letters = raw[k] if raw[k][0].islower() else raw[k][1:]
    letters = letters.replace("eFeA", "0").replace("cDdA", "1")
    whole = re.split("[a-zA-Z]", re.sub("[a-zA-Z]*$", "", letters))[-1]
    want = text(bits[off:])
    at = whole.find(want[:120])
    size = min(len(want), len(whole) - at)
    if at >= 0 and whole[at:at + size] == want[:size]:
        agree += 1
        shortest = min(shortest, size)
    else:
        print("level", k, "differs")
    if k + 1 < K:                                       # one level: a running parity, from the first settled token
        c = 1 ^ parity
        for i in range(off + used, N):
            c ^= bits[i]
            bits[i] = c
        o, u, _, tokens = level[k + 1]
        assert o == off + used and text(bits[o:o + u]) == tokens, k + 1
print(f"{agree} of {K} levels agree with the raw machine, at least {shortest} characters each")
sys.exit(agree != K)
