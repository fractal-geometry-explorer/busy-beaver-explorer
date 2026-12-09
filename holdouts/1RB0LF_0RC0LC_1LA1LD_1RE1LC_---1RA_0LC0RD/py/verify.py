"""Check the wall model against direct simulation: python3 py/verify.py DUMPFILE (from c/dump.c, every record)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *
lines = (l.split() for l in open(sys.argv[1]))
first = next(lines)
st = from_string(first[2]); t = int(first[0])
nf = ng = 0; checked = 0
every = int(sys.argv[2]) if len(sys.argv) > 2 else 1
verbose = len(sys.argv) > 3
for line in lines:
    for _ in range(every):
        st, k, f = step_pass(st); t += k
        if f: nf += 1
        else:
            ng += 1
            if verbose: print("generic", t, st)
    if int(line[0]) != t or st.string() != line[2]:
        print("MISMATCH", t, line[0]); print(st); print(from_string(line[2])); sys.exit(1)
    checked += 1
print(f"agree at {checked} checkpoints up to step {t}; fast passes {nf}, generic passes {ng}; final {st}")
