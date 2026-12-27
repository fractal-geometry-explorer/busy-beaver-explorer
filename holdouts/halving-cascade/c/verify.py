"""Check a hunt checkpoint: state.txt is complete (ends with END, item counts match) and events.txt has whole lines."""
import os, sys
d = os.environ.get("LR_CKPT", ".")
p = os.path.join(d, "state.txt")
if not os.path.exists(p):
    sys.exit(0)
L = open(p).read().split("\n")
assert L[-2] == "END" and L[-1] == "", "state.txt is cut off"
steps, st, dr, macro, halted = L[0].split()
n0 = int(L[1]); n1 = int(L[2 + n0])
assert len(L) == 5 + n0 + n1, "item counts do not match"
for x in L[2:2 + n0] + L[3 + n0:3 + n0 + n1]:
    a, b, n = map(int, x.split()); assert a in (0, 1) and b in (0, 1) and n >= 0
e = os.path.join(d, "events.txt")
if os.path.exists(e):
    t = open(e).read(); assert t == "" or t.endswith("\n")
print("ok steps", steps)
