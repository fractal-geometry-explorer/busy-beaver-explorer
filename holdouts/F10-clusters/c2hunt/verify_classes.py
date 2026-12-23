"""Checkpoint check for c2classes (longrun --verify): the counts of state.txt must add up."""
import os, sys
p = os.path.join(os.environ.get("LR_CKPT", "."), "state.txt")
if not os.path.exists(p): sys.exit(0)
L = open(p).read().split("\n")
h = L[0].split(); assert h[0] == "classes" and len(h) == 12, "header"
unit, nunits, classes, direct = int(h[5]), int(h[6]), int(h[7]), int(h[8])
dec = [int(x) for x in L[1].split()]; und = [int(x) for x in L[2].split()]
assert len(dec) == 64 and len(und) == 64 and 0 <= unit <= nunits, "shape"
assert sum(dec) + sum(und) + int(h[9]) >= classes >= sum(dec) + sum(und) and direct == sum(und), "counts"
print("ok classes unit", unit, "of", nunits)
