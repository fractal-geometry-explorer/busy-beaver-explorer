"""collect canonical states: python3 collect.py MACHINE K MAXSTEPS OUT.pkl"""
import sys, pickle
import canon
m, k, mx, out = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]) if sys.argv[3] != "inf" else None, sys.argv[4]
nmax = int(sys.argv[5]) if len(sys.argv) > 5 else 10**9
c = canon.C(m, k); seq = []
while len(seq) < nmax and (mx is None or c.run.steps < mx):
    r = c.next_state()
    if r is None or isinstance(r[0], str): seq.append(r); print(r); break
    seq.append(r)
    if len(seq) % 200 == 0:
        pickle.dump(seq, open(out, "wb")); print(len(seq), len(str(c.run.steps)), flush=True)
pickle.dump(seq, open(out, "wb"))
