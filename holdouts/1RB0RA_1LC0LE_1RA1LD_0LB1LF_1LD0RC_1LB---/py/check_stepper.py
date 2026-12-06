"""Check the explainer's step-through panel against this folder's Python (python3 py/check_stepper.py [carries]):
writes the tapes of the first carries of the counter D by carry.py (rule, or the exact machine at the tape end) and
runs node py/check_stepper.js with them."""
import os, sys, subprocess, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import frontmap as F, carry as C

n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
ls = F.level_state(F.START)
E, tail = ls[3][1:], ls[4]
out = [C.lbits(E, tail)]
for _ in range(n):
    r = C.rulecarry(E, tail)
    E, tail = r if r is not None else C.tmcarry(E, tail)
    out.append(C.lbits(E, tail))
with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
    f.write("\n".join(out) + "\n")
sys.exit(subprocess.call(["node", os.path.join(HERE, "check_stepper.js"), f.name]))
