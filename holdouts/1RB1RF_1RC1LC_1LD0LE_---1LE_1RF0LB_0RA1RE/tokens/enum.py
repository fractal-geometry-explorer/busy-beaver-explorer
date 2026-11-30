"""Adversarial check: a left-end configuration (state, first token) followed by every word of N tokens from an
alphabet, then a fixed random tail of usual tokens. usage: enum.py STATE FIRST N ALPHABET TAILSEED LEAD (zeros from the head to the leftmost 1)"""
import itertools, random, sys
T = {"a": "1.1", "b": "1.1.7", "c": "1.1.7.7", "d": "1.1.5", "e": "1.5", "f": "1.1.7.5.7", "g": "1.1.7.5"}
cells = lambda t: "0".join("1" * int(r) for r in t.split("."))
S, first, N, alpha, seed, nlead = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
rng = random.Random(seed); tail = "".join(cells(T[rng.choice("abc")]) + "00" for _ in range(400))
lead = "0" * nlead
for w in itertools.product(alpha, repeat=N):
    print(S, lead + cells(first) + "00" + "".join(cells(T[x]) + "00" for x in w) + tail + "0" * 64)
