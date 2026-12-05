"""rsim_dump's exact stops against a direct cell-by-cell run (small step counts) and against xsim (larger ones)."""
import random, subprocess, sys, os
from test_xsim import direct, MS
from xsim import Sim
HERE = os.path.dirname(os.path.abspath(__file__))
def rsim(m, ts, secs=60):
    f = "/tmp/rt_%s.txt" % m[:20]
    open(f, "w").write("".join("%s\n" % hex(t) for t in sorted(ts)))
    out = subprocess.run([HERE + "/lean/out/rsim_dump", m, str(secs), "@" + f], capture_output=True, text=True).stdout
    return {int(l.split()[1], 16): l.split()[2] for l in out.splitlines() if l.startswith("T ") and "FAIL" not in l}, out
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 2)
bad = 0
for m in MS:
    ts = sorted(set([1, 2, 3, 100] + [random.randrange(1, 3 * 10**6) for _ in range(60)]))
    ref = direct(m, ts)
    got, out = rsim(m, ts)
    nb = sum(got.get(t) != ref.get(t) for t in ts)
    bad += nb
    print("direct", m, len(ts), "bad", nb, [l for l in out.splitlines() if "FAIL" in l][:2], flush=True)
    # larger: random targets below what xsim (K=2) reaches in 20 s
    s = Sim(m, 2); s.run(20)
    top = int(s.n)
    ts2 = sorted(set(random.randrange(10**6, top) for _ in range(40)))
    xs = {}
    Sim(m, 2).run(120, ts2, lambda t, h: xs.__setitem__(int(t), h))
    got2, out2 = rsim(m, ts2)
    nb2 = sum(1 for t in ts2 if t in xs and got2.get(t) != xs[t])
    bad += nb2
    print("xsim  ", m, "top 10^%.1f" % (len(str(top)) - 1), len(ts2), "compared", sum(t in xs and t in got2 for t in ts2), "bad", nb2,
          [l for l in out2.splitlines() if "FAIL" in l][:2], flush=True)
print("TOTAL BAD", bad)
