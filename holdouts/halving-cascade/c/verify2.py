"""Check a hunt2 checkpoint: state2.txt is complete, its words are over 0 and 1, events.txt has whole lines."""
import os, sys
d = os.environ.get("LR_CKPT", ".")
p = os.path.join(d, "state2.txt")
if not os.path.exists(p):
    sys.exit(0)
L = open(p).read().split("\n")
assert L[-2] == "END" and L[-1] == "", "state2.txt is cut off"
steps = int(L[0].split()[0])
n0 = int(L[1]); n1 = int(L[2 + n0])
assert len(L) == 5 + n0 + n1, "item counts do not match"
for x in L[2:2 + n0] + L[3 + n0:3 + n0 + n1]:
    w, n = x.split()
    assert set(w) <= {"0", "1"} and int(n) > 0
e = open(os.path.join(d, "events.txt")).read()
assert e == "" or e.endswith("\n")
print("ok steps", steps)
