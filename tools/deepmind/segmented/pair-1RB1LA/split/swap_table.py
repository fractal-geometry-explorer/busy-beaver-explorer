#!/usr/bin/env python3
"""Copy DeepMind's proof for machine X with the table replaced by machine Y's (same text otherwise).
usage: swap_table.py <cryptids> X Y <out.lean> <namespace-suffix>"""
import sys, re
cr, X, Y, out, ns = sys.argv[1:6]
p = f"{cr}/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_{X.replace('---','HHH')}/Proof.lean"
s = open(p).read()
def table(tm):
    rows = []
    for qi, q in enumerate(tm.split('_')):
        for b in range(2):
            t = q[3*b:3*b+3]
            if t == '---' or t[2] in 'HZ':
                rows.append(f"  | {qi}, {b} => none")
            else:
                rows.append(f"  | {qi}, {b} => some (some {ord(t[2])-65}, Stmt.write {t[0]} Dir.{'right' if t[1]=='R' else 'left'})")
    return "\n".join(rows) + "\n"
i = s.index("def target_tm : Machine (Fin 2) (Fin 6)\n") + len("def target_tm : Machine (Fin 2) (Fin 6)\n")
j = s.index("\n\n", i) + 1
assert s[i:j] == table(X), (s[i:j], table(X))
s = s[:i] + table(Y) + s[j:]
s = s.replace(f"namespace BusyBeaver.M_{X.replace('---','HHH')}", f"namespace BusyBeaver.Lead1.Twins.{ns}")
s = s.replace(f"end BusyBeaver.M_{X.replace('---','HHH')}", f"end BusyBeaver.Lead1.Twins.{ns}")
s = s.replace(X, Y)
open(out, "w").write(s)
