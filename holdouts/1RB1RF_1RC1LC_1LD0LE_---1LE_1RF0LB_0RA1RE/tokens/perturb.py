"""Perturbation test: rebuild a real checkpoint tape with its first m tokens shuffled or redrawn, run each, count halts.
usage: perturb.py SNAPS.txt LINE_INDEX VARIANT M TRIALS SEED  -> lines for runcfg"""
import random, re, sys
lines = open(sys.argv[1]).read().split("\n")
st, S, h, lo, hi, cells = lines[int(sys.argv[2])].split()
var, m, n, seed = sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
s = cells.lstrip("0"); lead = len(cells) - len(s)
parts = re.findall(r"1(?:0?1)*0*", s)            # token + its trailing zeros
toks = [re.match(r"1(?:0?1)*", p).group(0) for p in parts]; seps = [len(p) - len(t) for p, t in zip(parts, toks)]
rng = random.Random(seed)
for _ in range(n):
    T = toks[:]
    if var == "shuffle":
        head = T[:m]; rng.shuffle(head); T[:m] = head
    elif var == "draw":
        pool = toks[:200]; T[:m] = [rng.choice(pool) for _ in range(m)]
    elif var == "shufzone":      # shuffle tokens m..m+100 (inside, away from the left end)
        mid = T[m:m + 100]; rng.shuffle(mid); T[m:m + 100] = mid
    out = "0" * lead + "".join(t + "0" * z for t, z in zip(T, seps)) + "0" * 64
    print(S, out)
