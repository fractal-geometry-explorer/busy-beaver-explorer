"""Hub left end followed by random streams of N tokens drawn uniformly from a list of (token, separator) pairs
seen deep in the real tape, then a random abc tail. usage: weird.py STATE FIRST LEAD N TRIALS SEED POOL"""
import random, sys
cells = lambda t: "0".join("1" * int(r) for r in t.split("."))
S, first, lead, N, n, seed, pool = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
P = [(p.split(":")[0], int(p.split(":")[1])) for p in pool.split(",")]
rng = random.Random(seed)
for _ in range(n):
    tail = "".join(cells(rng.choice(["1.1", "1.1.7", "1.1.7.7"])) + "00" for _ in range(300))
    w = "".join(cells(t) + "0" * z for t, z in (rng.choice(P) for _ in range(N)))
    print(S, "0" * lead + cells(first) + "00" + w + tail + "0" * 64)
