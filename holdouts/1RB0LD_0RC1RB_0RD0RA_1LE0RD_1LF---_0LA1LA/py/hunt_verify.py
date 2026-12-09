# longrun --verify for the BMO 8 round hunt: state "n x c" must be sane (x, c >= 0, S = x + c grows 3..5 per round
# from 15 at round 0) and near.txt must parse with d = c - 2x + 2 in -2..3 and increasing rounds.
import os, sys
d = os.environ.get("LR_CKPT", ".")
n, x, c = map(int, open(os.path.join(d, "state")).read().split())
S = x + c
assert x >= 0 and c >= 0 and 15 + 3 * n <= S <= 15 + 5 * n, (n, x, c)
last = -1
for line in open(os.path.join(d, "near.txt")):
    if line.startswith("#") or not line.strip(): continue
    r, a, b, dd = map(int, line.split())
    assert dd == b - 2 * a + 2 and -2 <= dd <= 3 and r > last and r <= n, line
    last = r
print("ok", n, x, c)
