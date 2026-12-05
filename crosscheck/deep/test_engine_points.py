"""engine_points' hashes of rleaccel-family tapes against a direct run, for several settings."""
import sys
from engine_points import points
from test_xsim import direct, MS
bad = 0
cases = [("rleaccel_rec.py", dict(K=2)), ("rleaccel_rec.py", dict(K=3, back=True)), ("rleaccel.py", dict(K=2)),
         ("rleaccel_auto.py", dict(schedule="2b2@0,3@300,1m@700")), ("rleaccel_auto.py", dict(schedule="4@0,2m@500"))]
for m in MS[:4]:
    for tool, kw in cases:
        run = dict(machine=m, tool=tool, macro=2000, **kw)
        got = []
        try:
            points(m, run, npoints=20, out=got.append)
        except Exception as e:
            print("ERR", m, tool, kw, repr(e)); continue
        es = [l.split() for l in got if l.startswith("E ")]
        es = [(int(a[1], 16), a[2]) for a in es if int(a[1], 16) < 3 * 10**6]
        ref = direct(m, [t for t, _ in es])
        nb = sum(ref.get(t) != h for t, h in es)
        bad += nb
        print(m, tool, kw, "points", len(es), "bad", nb, got[-1], flush=True)
print("TOTAL BAD", bad)
