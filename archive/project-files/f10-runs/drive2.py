"""Long accelerated run with checkpoints that survive restarts.
usage: python3 drive2.py MACHINE K     (state in /mnt/project-files/f10-runs/MACHINE.pkl, log in MACHINE.log)"""
import sys, os, pickle, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rleaccel import Sim
D = "/mnt/project-files/f10-runs/"
m, k = sys.argv[1], int(sys.argv[2])
pk, lg = D + m + ".pkl", D + m + ".log"
if os.path.exists(pk):
    s = pickle.load(open(pk, "rb"))
else:
    s = Sim(m, k)
def f(n):
    return "%.6g" % n if n < 10**300 else "2^%d" % n.bit_length()
t0 = time.time(); last = t0
while not s.halted and not s.nonhalt:
    s.run(s.nmacro + 2000000)
    if time.time() - last > 900 or s.halted or s.nonhalt:
        last = time.time()
        pickle.dump(s, open(pk + ".tmp", "wb"), protocol=4)
        os.replace(pk + ".tmp", pk)
        open(lg, "a").write("%s macro %d steps %d (%s) width %d halted=%s nonhalt=%s\n" % (
            time.strftime("%Y-%m-%d %H:%M", time.gmtime()), s.nmacro, s.steps, f(s.steps), s.width(), s.halted, s.nonhalt))
