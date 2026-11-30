"""Keep the first K tokens of a real checkpoint, replace the rest by N random tokens.
usage: randright.py SNAPS IDX K N MODE TRIALS SEED ; MODE: real (draw from that tape's tokens), abc (uniform a,b,c), ab (uniform a,b)"""
import random, re, sys
st, S, h, lo, hi, cells = open(sys.argv[1]).read().split("\n")[int(sys.argv[2])].split()
K, N, mode, n, seed = int(sys.argv[3]), int(sys.argv[4]), sys.argv[5], int(sys.argv[6]), int(sys.argv[7])
s = cells.lstrip("0"); lead = len(cells) - len(s)
parts = re.findall(r"1(?:0?1)*0*", s)
toks = [re.match(r"1(?:0?1)*", p).group(0) for p in parts]
T = {"a": "101", "b": "1010" + "1" * 7, "c": "1010" + "1" * 7 + "0" + "1" * 7, "d": "101011111"}
rng = random.Random(seed)
for _ in range(n):
    if mode == "real": R = [rng.choice(toks) for _ in range(N)]
    else: R = [T[rng.choice(mode)] for _ in range(N)]
    out = "0" * lead + "".join(p for p in parts[:K]) + "".join(t + "00" for t in R) + "0" * 64
    print(S, out)
